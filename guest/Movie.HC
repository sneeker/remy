#include "Hol.HC"
#include "Reel.HC"

CDC *movie_image=NULL;

U0 MovieDraw(CDC *dc)
{
    if (movie_image) MemCpy(dc->body,movie_image->body,640*480);
}

U0 Play(U8 *path="::/MOVIE.BIN")
{
    I64 pci,bus,dev,fun,mixer,master,size,i,x,y,filled=0,played=0,civ,left,last_civ=0;
    I64 samples,total,top,bottom,frame,last=-1,drawn=0,width,height,fps,frames,sound,key=0,code,volume=0;
    U32 *header,*list,*row,*below,wide[256],rows[360];
    U64 *palette;
    CDC *image;
    U64 previous;
    U8 *movie,*video,*audio,*source;
    pci=PCIClassFind(0x040100,0);
    if (pci<0) {
        "no AC97 device\n";
        return;
    }
    bus=pci.u8[2];
    dev=pci.u8[1];
    fun=pci.u8[0];
    "loading %s\n",path;
    movie=FileRead(path,&size);
    if (!movie) return;
    header=movie;
    if (size<160 || header[0]!=0x31564D52) {
        "not a movie\n";
        Free(movie);
        return;
    }
    width=header[1];
    height=header[2];
    fps=header[3];
    frames=header[4];
    sound=header[5];
    palette=movie+32;
    video=movie+160;
    audio=video+frames*(width*height/2);
    HolReset;
    if (!h_admissible(HiOfI64(header[0]),HiOfI64(width),HiOfI64(height),HiOfI64(fps),
        HiOfI64(frames),HiOfI64(sound),HiOfI64(size)) || movie+size>=0x100000000) {
        "unsupported movie\n";
        Free(movie);
        return;
    }
    "%d frames at %d fps, %d bytes of audio\n",frames,fps,sound;
    mixer=PCIReadU32(bus,dev,fun,0x10)&0xFFFC;
    master=PCIReadU32(bus,dev,fun,0x14)&0xFFFC;
    PCIWriteU16(bus,dev,fun,4,PCIReadU16(bus,dev,fun,4)|5);
    OutU32(master+0x2C,2);
    Sleep(100);
    OutU16(mixer,0);
    OutU16(mixer+2,0);
    OutU16(mixer+0x18,0x0808);
    OutU8(master+0x1B,2);
    while (InU8(master+0x1B)&2) Yield;
    list=CAlloc(256,Fs->code_heap);
    total=sound/65536;
    OutU32(master+0x10,list);
    for (i=0;i<256;i++) wide[i]=HiToI64(h_spread(HiOfI64(i)));
    for (i=0;i<360;i++) rows[i]=HiToI64(h_origin(HiOfI64(i/2),HiOfI64(i&1)));
    image=DCNew(640,480);
    MemSet(image->body,header[6],640*480);
    for (i=0;i<16;i++) GrPaletteColorSet(i,palette[i]);
    movie_image=image;
    previous=gr.fp_final_scrn_update;
    gr.fp_final_scrn_update=&MovieDraw;
    while (h_wanted(HiOfI64(total),HiOfI64(0),HiOfI64(filled))) {
        i=HiToI64(h_slot(HiOfI64(filled)));
        list[2*i]=audio+HiToI64(h_address(HiOfI64(filled)));
        list[2*i+1]=32768;
        filled++;
    }
    OutU8(master+0x15,filled-1);
    OutU8(master+0x1B,1);
    while (key!=CH_ESC) {
        HolReset;
        do {
            civ=InU8(master+0x14);
            left=InU16(master+0x18);
        } while (civ!=InU8(master+0x14));
        played+=HiToI64(h_advance(HiOfI64(civ),HiOfI64(last_civ)));
        last_civ=civ;
        while (h_wanted(HiOfI64(total),HiOfI64(played),HiOfI64(filled))) {
            i=HiToI64(h_slot(HiOfI64(filled)));
            list[2*i]=audio+HiToI64(h_address(HiOfI64(filled)));
            list[2*i+1]=32768;
            OutU8(master+0x15,i);
            filled++;
        }
        if (InU16(master+0x16)&2) break;
        samples=HiToI64(h_position(HiOfI64(played),HiOfI64(left)));
        frame=HiToI64(h_pick(HiOfI64(fps),HiOfI64(frames),HiOfI64(samples)));
        if (frame!=last) {
            source=video+frame*28800;
            for (y=0;y<180;y++) {
                top=rows[2*y];
                bottom=rows[2*y+1];
                row=image->body+top;
                below=image->body+bottom;
                for (x=0;x<160;x++) {
                    row[x]=wide[*source];
                    below[x]=wide[*source++];
                }
            }
            last=frame;
            drawn++;
        }
        key=0;
        if (ScanKey(&key,&code)) {
            if (code.u8[0]==SC_CURSOR_UP) volume=HiToI64(h_louder(HiOfI64(volume)));
            if (code.u8[0]==SC_CURSOR_DOWN) volume=HiToI64(h_softer(HiOfI64(volume)));
            OutU16(mixer+2,HiToI64(h_attenuation(HiOfI64(volume))));
        }
        Sleep(1);
    }
    OutU8(master+0x1B,0);
    gr.fp_final_scrn_update=previous;
    for (i=0;i<16;i++) GrPaletteColorSet(i,gr_palette_std[i]);
    Sleep(100);
    movie_image=NULL;
    DCDel(image);
    Free(list);
    Free(movie);
    HolReset;
    "drew %d of %d frames\n",drawn,frames;
}
