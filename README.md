Pixel expressions compile to native x86_64 for TempleOS through an Isabelle/HOL compiler, with proofs of constant folding, register allocation, bounded branching and instruction level execution of the emitted bytes

[![i like men](media/demo.gif)](media/demo.mp4)

## Build

It uses Isabelle2026 and Python, plus NumPy and FFmpeg for video:

```sh
make check
make payload
```

Copy `.build/payload/*` onto `C:/` in TempleOS and run:

```c
#include "C:/Remy.HC";
Verify;
Show(0);
```

## Usage

Compile, simulate and evaluate a shader, with both results returning `3`:

```sh
.build/remy examples/Rings.remy /tmp/rings.bin
.build/remy simulate /tmp/rings.bin 17 23 41
.build/remy eval examples/Rings.remy 17 23 41
```

Compare against the original stack backend:

```sh
make measure
```

## Live

Build a guest image, boot it and reload the shader on every edit:

```sh
make guest TEMPLE_ISO=/path/to/TempleOS.ISO
qemu-system-x86_64 -m 512 -smp 2 -cdrom .build/guest.iso \
  -chardev socket,id=live,path=/tmp/remy.sock,server=on,wait=off \
  -serial chardev:live &
python3 cli/watch.py examples/Rings.remy --socket /tmp/remy.sock
```

## Movie

Build and boot a disc from any video with sound:

```sh
make movie VIDEO=clip.mp4 TEMPLE_ISO=/path/to/TempleOS.ISO
qemu-system-x86_64 -m 1024 -smp 2 -cdrom .build/movie.iso -boot d \
  -audiodev pa,id=sound -device AC97,audiodev=sound
```

Play it in TempleOS, using the up and down arrows for volume and Escape to stop:

```c
#include "Movie.HC";
Play;
```

Its [arithmetic](src/Playback.thy) is proved and [generated into HolyC](src/holy/Reel.thy), while the device code, copy loop and converter are not verified

## Silicon

The interpreter is proved sound against the x86 semantics and replayed against the host CPU on random programs:

```sh
python3 tests/silicon.py
```

## HolyC

The whole verified compiler also runs inside TempleOS as generated HolyC:

```c
#include "C:/Shade.HC";
Shade("(xor x y)");
```

Check it against the Poly/ML build:

```sh
make holy TEMPLE_ISO=/path/to/TempleOS.ISO
```
