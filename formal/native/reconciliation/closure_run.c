/* Linked against the original, repaired-policy object. No replacement
   instruction or helper bodies. Branches in these sequences are direct
   invocations, not instruction fetches. */
extern void write_mem(uint64_t,uint64_t);
extern uint64_t read_mem(uint64_t);
int observation = -1;
static void prepare(int mode) {
    /* initialize */
}
static void dump(void) {
    /* registers */
}
static void invoke(int64_t *record) {
    target=record[0];
    int64_t *args=record+1;
    /* execute */
    if(!have_exception && result!=UNIT) _exit(64);
    if(have_exception) {
        switch(current_exception->kind) {
        case Kind_zError_ExceptionTaken:
            if(current_exception->variants.zError_ExceptionTaken!=UNIT) _exit(86);
            break;
        case Kind_zError_Undefined:
            if(current_exception->variants.zError_Undefined!=UNIT) _exit(87);
            break;
        case Kind_zError_Unpredictable:
            if(current_exception->variants.zError_Unpredictable!=UNIT) _exit(88);
            break;
        default: _exit(89);
        }
    }
    out("end %d ",have_exception?(int)current_exception->kind:-1);
    dump();
}
int main(int argc, char **argv) {
    struct rlimit limit={0,0};
    if(argc!=2 || setrlimit(RLIMIT_CORE,&limit)) return 10;
    if(setvbuf(stdin,NULL,_IONBF,0)) return 18;
    stream=fopen(argv[1],"wb");
    if(!stream) return 11;
    model_init();
    if(z__InitSystem(UNIT)!=UNIT || have_exception) return 12;
    uint64_t count, pairs[2];
    if(fread(&count,sizeof count,1,stdin)!=1 || count>10000) return 31;
    for(uint64_t j=0;j<count;j++) {
        if(fread(pairs,sizeof pairs,1,stdin)!=1 || pairs[1]>255) return 32;
        write_mem(pairs[0],pairs[1]);
        if(read_mem(pairs[0])!=pairs[1]) return 33;
    }
    int64_t program[68];
    int index=0;
    while(fread(program,sizeof program,1,stdin)==1) {
        int length=program[1];
        if(length<0 || length>2) return 34;
        pid_t child=fork();
        if(child<0) return 14;
        if(!child) {
            prepare(program[0]);
            if(length==0) {
                out("%lld ",program[0]);
                dump();
            }
            for(int j=0;j<length;j++) {
                if(have_exception) _exit(85);
                observation=index+j;
                out("%d %lld %d ",observation,program[0],j);
                invoke(program+2+j*33);
            }
            if(fflush(stream)!=0) _exit(65);
            _exit(0);
        }
        int status;
        if(waitpid(child,&status,0)!=child || status) {
            fprintf(stderr,"program at %d returned status %d\n",index,status);
            return 15;
        }
        if(fseek(stream,0,SEEK_END)) return 16;
        index+=length;
    }
    model_fini();
    return (!feof(stdin) || fclose(stream))?17:0;
}
