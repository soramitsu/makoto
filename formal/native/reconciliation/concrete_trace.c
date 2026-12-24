
// Appended to the complete policy model. Calls use the original helper
// definitions, including their global storage, exception and memory state.
#undef main
#include <unistd.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/wait.h>
static FILE *stream;
#define out(...) fprintf(stream,__VA_ARGS__)
static int target;
/* definitions */
/* observe */
/* wrappers */
/* bodies */
static uint64_t *const gprs[] = { /* gprs */ };
static void vector_bank(zz5vecz8z5bvz9 bank) {
    out("%zu ",bank.len);
    for(size_t j=0;j<bank.len;j++)
        gmp_fprintf(stream,"%lu:%Zx ",(unsigned long)bank.data[j].len,*bank.data[j].bits);
}
static void run_case(int mode, int traced, int64_t *args) {
    alarm(5);
    zCPTR_EL3.zbits=0x1100;
    zZCR_EL3.zbits=(mode&8)?3:0;
    zSMCR_EL3.zbits=(1ULL<<30)|zZCR_EL3.zbits;
    zTCR_EL3.zbits=16;
    zCPACR_EL1.zbits=3ULL<<20;
    zFPEXC32_EL2.zbits=1ULL<<30;
    zPSTATE=(struct zProcState){.zEL=3,.zI=1,.zF=1,.zA=1,.zD=1,.zZA=1,
                                 .zSM=(mode&1),.zC=1};
    if(mode&2) {
        zPSTATE=(struct zProcState){.znRW=1,.zEL=0,.zM=16,.zC=1};
        z__currentCond=14;
        z__ThisInstr=0xee004e10;
        z__ThisInstrEnc=z__A32;
    }
    z__BranchTaken=false;
    z_PC=4096;
    for(int i=0;i<31;i++) *gprs[i]=4096+i*64;
    for(int i=0;i<32;i++) mpz_set_ui(*z_Z.data[i].bits,0x0304050607080910ULL+i);
    for(int i=0;i<16;i++) mpz_set_ui(*z_P.data[i].bits,(mode&4)?0:((mode&8)?UINT64_MAX:65535));
    if(mode&4) {
        zPSTATE.zC=0; zPSTATE.zV=1; zPSTATE.zN=1;
        for(int i=0;i<31;i++) *gprs[i]=0x80000000ULL+(i+1)*32;
        for(int i=0;i<32;i++) {
            mpz_mul_2exp(*z_Z.data[i].bits,*z_Z.data[i].bits,64);
            mpz_add_ui(*z_Z.data[i].bits,*z_Z.data[i].bits,0x8100810081008100ULL+i);
        }
    }
    sail_int number[32];
    for(int i=0;i<32;i++) mpz_init_set_si(number[i],args[i]);
    unit result;
    switch(target) {
        /* cases */
        default: _exit(63);
    }
    if(!have_exception && result!=UNIT) _exit(64);
    out("end %d ",have_exception?(int)current_exception->kind:-1);
    observe();
    out("bank %d %llu %llu ",z__BranchTaken,z_PC,zSP_EL0);
    for(int j=0;j<31;j++) out("%llu ",*gprs[j]);
    dump_zProcState(zPSTATE);
    dump_zFPSR_Type(zFPSR);
    vector_bank(z_Z);
    vector_bank(z_P);
    vector_bank(z_ZA);
    gmp_fprintf(stream,"%lu:%Zx ",(unsigned long)z_ZT0.len,*z_ZT0.bits);
    if(fflush(stream)!=0) _exit(65);
    _exit(0);
}
int main(int argc, char **argv) {
    struct rlimit limit={0,0};
    if(argc!=2 || setrlimit(RLIMIT_CORE,&limit)) return 10;
    if(setvbuf(stdin,NULL,_IONBF,0)) return 18;
    stream=fopen(argv[1],"wb");
    if(!stream) return 11;
    model_init();
    if(z__InitSystem(UNIT)!=UNIT || have_exception || z_Z.len!=32 || z_P.len!=16) return 12;
    int64_t input[35];
    while(fread(input,sizeof(input),1,stdin)==1) {
        target=input[0];
        out("%d %lld ",target,input[2]);
        if(fflush(stream)) return 13;
        pid_t child=fork();
        if(child<0) return 14;
        if(!child) run_case(input[1],input[2],input+3);
        int status;
        if(waitpid(child,&status,0)!=child) return 15;
        if(fseek(stream,0,SEEK_END)) return 16;
        out("status %d\n",status);
    }
    model_fini();
    return (!feof(stdin) || fclose(stream))?17:0;
}

