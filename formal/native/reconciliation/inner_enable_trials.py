"""Independent EL3 smoke tests of the generated CheckSVEEnabled."""
import struct

import inner_effects_trials as effects
from open_operands import check

MAIN = r"""
#include <unistd.h>
#include <sys/wait.h>
struct zEDSCR_Type {uint64_t zbits;};
extern struct zEDSCR_Type z_EDSCR;
extern struct zexception *current_exception;
extern bool zHaveSME(unit);
static void output(uint64_t x) {
    if(fwrite(&x,8,1,stdout)!=1) _exit(15);
}
int main(void) {
    model_init();
    if(z__InitSystem(UNIT)!=UNIT || have_exception || !zHaveSVE(UNIT)) return 10;
    for(int i=0;i<24;i++) {
        pid_t child=fork();
        if(child<0) return 11;
        if(child==0) {
            zCPTR_EL3.zbits=((i&1)<<8)|((i&2)<<9)|((i&4)<<10);
            zPSTATE=(struct zProcState){.zEL=3,.zD=1,.zA=1,.zI=1,.zF=1,.zSM=(i>>3)&1};
            z_EDSCR.zbits=i<16?1:65536;
            zESR_EL3.zbits=0;
            struct zProcState before=zPSTATE;
            uint64_t pc=z_PC;
            output(zHaveSME(UNIT));
            if(have_exception || zCheckSVEEnabled(UNIT)!=UNIT) _exit(12);
            int exception=have_exception?current_exception->kind:0;
            if(have_exception && exception!=Kind_zError_ExceptionTaken &&
               exception!=Kind_zError_Undefined) _exit(13);
            if(exception!=Kind_zError_ExceptionTaken &&
               (memcmp(&before,&zPSTATE,sizeof before)!=0 || pc!=z_PC)) _exit(14);
            output(exception);
            output(zESR_EL3.zbits);
            output(zPSTATE.zEL);
            if(fflush(stdout)!=0) _exit(16);
            _exit(0);
        }
        int code;
        if(waitpid(child,&code,0)!=child || !WIFEXITED(code)) return 17;
        if(WEXITSTATUS(code)!=0) return WEXITSTATUS(code);
    }
    model_fini();
    return 0;
}
"""


def harness(model):
    start = model.index(b"\nenum kind_zexception {")
    stop = model.index(b"\nstatic void CREATE(zexception)",start)
    for piece in ("struct zEDSCR_Type z_EDSCR;","bool zHaveSME(unit);",
                  "struct zEDSCR_Type {uint64_t zbits;};","struct zCPTR_EL3_Type zCPTR_EL3;"):
        check(("\n"+piece+"\n").encode() in model,"EL3 driver ABI")
    return "\n".join([effects.ABI,effects.native.reset.abi(model),
                       model[start:stop].decode(),MAIN]).encode()



def expected(machine,paths):
    syndrome = {"sve":0x66000000,"sme":0x76000000,"fp":0x1fe00000,
                "normal":0,"undefined":0}
    observations = bytearray()
    for i in range(24):
        ctx = dict(EL=3,SM=(i>>3)&1,FEAT_SME=1,FEAT_SVE=1,EDSCR_STATUS=int(i<16),
                   EDSCR_SDD=int(i>=16),CPTR_EL3_EZ=i&1,CPTR_EL3_TFP=(i>>1)&1,
                   CPTR_EL3_ESM=(i>>2)&1)
        for k in ("EL3SDDUndefPriority","EL3SDDUndef"):
            ctx[k] = machine.run(k,ctx)
        cause,level = machine.run(paths.ROOT,ctx)
        error = {"normal":0,"undefined":6}.get(cause,1)
        check(level==(3 if error==1 else 0),"unexpected target")
        observations.extend(struct.pack("<4Q",1,error,syndrome[cause],3))
    return bytes(observations)
