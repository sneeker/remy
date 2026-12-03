import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import numpy


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tests'))

from guest import image


WIDTH, HEIGHT, RATE, CHUNK = 320, 180, 48000, 65536
HEADER = struct.Struct('<4s7I')


def ffmpeg(source, *arguments):
    subprocess.run(['ffmpeg', '-v', 'error', '-nostdin', '-y', '-i', source, *arguments], check=True)


def convert(source, destination, fps):
    scale = (f'fps={fps},scale={WIDTH}:{HEIGHT}:force_original_aspect_ratio=decrease,'
             f'pad={WIDTH}:{HEIGHT}:(ow-iw)/2:(oh-ih)/2')
    graph = (f'[0:v]{scale},split[a][b];[a]palettegen=max_colors=16:reserve_transparent=0[p];'
             '[b][p]paletteuse=dither=bayer:bayer_scale=3')
    with tempfile.TemporaryDirectory(prefix='movie') as directory:
        video, audio = Path(directory) / 'video', Path(directory) / 'audio'
        ffmpeg(source, '-filter_complex', graph, '-f', 'rawvideo', '-pix_fmt', 'pal8', video)
        ffmpeg(source, '-map', '0:a:0', '-ac', '2', '-ar', str(RATE), '-f', 's16le', audio)
        raw = numpy.fromfile(video, numpy.uint8).reshape(-1, WIDTH*HEIGHT+1024)
        sound = audio.read_bytes()
    pixels = raw[:, :WIDTH*HEIGHT]
    if not len(raw) or not sound or pixels.max() > 15:
        raise ValueError('expected video, audio and at most 16 colours')
    colours = raw[0, WIDTH*HEIGHT:].reshape(256, 4)[:16].astype(numpy.uint64)*257
    palette = colours[:, 0] | colours[:, 1] << 16 | colours[:, 2] << 32
    black = int(colours[:, :3].sum(axis=1).argmin())
    packed = pixels[:, 0::2] << 4 | pixels[:, 1::2]
    sound += bytes(CHUNK - len(sound) % CHUNK)
    with destination.open('wb') as stream:
        stream.write(HEADER.pack(b'RMV1', WIDTH, HEIGHT, fps, len(raw), len(sound), black, 0))
        stream.write(palette.astype('<u8').tobytes())
        stream.write(packed.tobytes())
        stream.write(sound)
    return len(raw), len(sound)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source')
    parser.add_argument('template', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--fps', type=int, default=15, choices=range(1, 31), metavar='1..30')
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='movie') as directory:
        movie = Path(directory) / 'movie'
        frames, sound = convert(options.source, movie, options.fps)
        files = {p.name: p.read_bytes() for p in (ROOT / '.build/payload').iterdir()}
        files['MOVIE.BIN'] = movie.read_bytes()
    image(options.template, options.destination, files, b'Cd("::/");;\n', readonly=True)
    print(f'{frames} frames at {options.fps} fps, {sound/(RATE*4):.1f}s of audio, '
          f'{options.destination.stat().st_size} bytes')

if __name__ == '__main__':
    main()
