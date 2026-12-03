CDC *movie_image=NULL;

U0 MovieDraw(CDC *dc)
{
    if (movie_image) MemCpy(dc->body,movie_image->body,640*480);
}

U0 Play(U8 *path="::/MOVIE.BIN")
{
    I64 pci,bus,dev,fun,mixer,master,size,i,x,y,filled=0,played=0,civ,left,last_civ=0;
    I64 samples,total,frame,last=-1,drawn=0,width,height,fps,frames,sound,key=0;
    U32 *header,*list,*row,*below,wide[256];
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
    if (width!=320 || height!=180 || size!=audio+sound-movie || audio+sound>=0x100000000) {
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
    for (i=0;i<256;i++) {
        x=i>>4;
        y=i&15;
        wide[i]=x|x<<8|y<<16|y<<24;
    }
    image=DCNew(640,480);
    MemSet(image->body,header[6],640*480);
    for (i=0;i<16;i++) GrPaletteColorSet(i,palette[i]);
    movie_image=image;
    previous=gr.fp_final_scrn_update;
    gr.fp_final_scrn_update=&MovieDraw;
    while (filled<total && filled<31) {
        list[2*filled]=audio+filled*65536;
        list[2*filled+1]=32768;
        filled++;
    }
    OutU8(master+0x15,filled-1);
    OutU8(master+0x1B,1);
    while (key!=CH_ESC) {
        do {
            civ=InU8(master+0x14);
            left=InU16(master+0x18);
        } while (civ!=InU8(master+0x14));
        played+=(civ-last_civ)&31;
        last_civ=civ;
        while (filled<total && filled<played+31) {
            i=filled&31;
            list[2*i]=audio+filled*65536;
            list[2*i+1]=32768;
            OutU8(master+0x15,i);
            filled++;
        }
        if (InU16(master+0x16)&2) break;
        samples=played*32768+32768-left;
        frame=samples/2*fps/48000;
        if (frame>=frames) frame=frames-1;
        if (frame!=last) {
            source=video+frame*28800;
            for (y=0;y<180;y++) {
                row=image->body+(60+2*y)*640;
                below=row+160;
                for (x=0;x<160;x++) {
                    row[x]=wide[*source];
                    below[x]=wide[*source++];
                }
            }
            last=frame;
            drawn++;
        }
        key=ScanChar;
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
    "drew %d of %d frames\n",drawn,frames;
}
