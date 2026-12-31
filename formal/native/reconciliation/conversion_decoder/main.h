/* The driver never calls a decoder by name. Bits 9 through 0 are free
   register fields in every selected top-level instruction clause. */
int float_probe(void) {
    model_init();
    if (z__InitSystem(UNIT)!=UNIT || have_exception) return 21;
    sail_int pc;
    CREATE(sail_int)(&pc);
    mpz_set_ui(pc,0);
    int64_t index=znum_of_Feature(zFEAT_JSCVT);
    if (index<0 || index>=zFeatureImpl.len) return 22;
    uint32_t request[4];
    for (;;) {
        size_t got=fread(request,1,sizeof request,stdin);
        if (!got && feof(stdin)) break;
        if (got!=sizeof request) return 23;
        unsigned seed=request[0], tag=request[1], js=request[2], rounding=request[3];
        if ((seed & 1023) || js>1 || rounding>3) return 24;
        zFeatureImpl.data[index]=js;
        zFPCR.zbits=((uint64_t)rounding)<<22;
        uint8_t reference[7];
        for (unsigned low=0;low<1024;low++) {
            mpz_set_ui(zSEE,0);
            invoked=0;
            wanted_d=low&31;
            wanted_n=low>>5;
            memset(fields,0,sizeof fields);
            if (z__DecodeA64_DataProcFPSIMD(pc,seed|low)!=UNIT ||
                mpz_cmp_ui(zSEE,tag)) return 25;
            if (have_exception) {
                if (invoked || current_exception->kind!=Kind_zError_Undefined ||
                    current_exception->variants.zError_Undefined!=UNIT ||
                    !throw_location || !*throw_location) return 26;
                unsigned line,start,end,col;
                int last=-1;
                if (sscanf(*throw_location,"src/instrs64.sail:%u.%u-%u.%u%n",
                           &line,&start,&end,&col,&last)!=4 || last<0 ||
                    (*throw_location)[last] || line!=end || line>=65536 ||
                    start!=14 || col!=38) return 27;
                fields[1]=line&255;
                fields[2]=line>>8;
                have_exception=false;
            } else if (invoked!=1) return 28;
            if (!low) memcpy(reference,fields,sizeof fields);
            else if (memcmp(reference,fields,sizeof fields)) return 29;
        }
        if (fwrite(reference,1,sizeof reference,stdout)!=sizeof reference) return 30;
    }
    KILL(sail_int)(&pc);
    model_fini();
    return fflush(stdout)!=0;
}
