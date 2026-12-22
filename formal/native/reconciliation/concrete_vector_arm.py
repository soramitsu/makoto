"""Static A64 assembly for independent AdvSIMD fingerprinting on Apple Silicon."""
import struct
import subprocess
from open_operands import check
from operand_proofs import digest

# Only the listed scalar FP and AdvSIMD families enter this straight-line
# assembly. Their destinations are restricted to V0 or X0, plus flags.
# All other writable scratch and FP control state is restored on return.
FRAME = struct.Struct("<15Q")
PRE = """\
.text
.p2align 2
.globl _run_vector
_run_vector:
    stp d8, d9, [sp, #-64]!
    stp d10, d11, [sp, #16]
    stp d12, d13, [sp, #32]
    stp d14, d15, [sp, #48]
    mov x9, x0
    adr x10, L_select
    add x10, x10, x1, lsl #3
    mrs x11, fpcr
    mrs x12, fpsr
    ldr x13, [x9,#96]
    lsl x13, x13, #28
    msr nzcv, x13
    ldr x13, [x9,#104]
    msr fpcr, x13
    ldr x13, [x9,#112]
    msr fpsr, x13
    isb
    ldp x0, x1, [x9]
    ldp x2, x3, [x9,#16]
    ldp q0, q1, [x9,#32]
    ldp q2, q3, [x9,#64]
"""+ "".join(f"    movi v{i}.16b, #0\n" for i in range(4,32))+"""\
    br x10
L_select:
"""
POST = """\
L_done:
    stp x0, x1, [x9]
    stp x2, x3, [x9,#16]
    stp q0, q1, [x9,#32]
    stp q2, q3, [x9,#64]
    mrs x13, nzcv
    lsr x13, x13, #28
    str x13, [x9,#96]
    mrs x13, fpcr
    str x13, [x9,#104]
    mrs x13, fpsr
    str x13, [x9,#112]
    msr fpcr, x11
    msr fpsr, x12
    isb
    ldp d14, d15, [sp, #48]
    ldp d12, d13, [sp, #32]
    ldp d10, d11, [sp, #16]
    ldp d8, d9, [sp], #64
    ret
"""
HOST = r"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
#include <signal.h>
extern void run_vector(uint64_t *, unsigned);
static sigjmp_buf restore;
static volatile sig_atomic_t checking;
static void invalid(int sig) {
    if (sig != SIGILL || !checking) _Exit(17);
    siglongjmp(restore,1);
}
static int run(uint64_t *state, unsigned selector) {
    if (sigsetjmp(restore,1)) {
        checking = 0;
        return 1;
    }
    checking = 1;
    run_vector(state,selector);
    checking = 0;
    return 0;
}
int main(void) {
    struct sigaction act = {0};
    act.sa_handler = invalid;
    sigemptyset(&act.sa_mask);
    if (sigaction(SIGILL,&act,NULL)) return 18;
    uint64_t state[15];
    while (fread(state,sizeof state,1,stdin)==1) {
        for (unsigned i=0;i<COUNT;i++) {
            uint64_t output[16];
            for (unsigned j=0;j<15;j++) output[j+1]=state[j];
            output[0]=run(output+1,i);
            if (fwrite(output,sizeof output,1,stdout)!=1) return 19;
        }
    }
    return ferror(stdin)||fflush(stdout);
}
"""


def source(words):
    # Materialize the switch only from the independently checked dispatch
    # intersection. The stored receipt is never used as an opcode source.
    body = []
    for word in words:
        check(0<=word<2**32 and (word>>25)&7==7 and (word&31==0 or
              word&0xff3fffff in (0x1e22e430,0x1e222030)),"unexpected SIMD word")
        body.append(f"    .long 0x{word:08x}\n    b L_done\n")
    return (PRE+"".join(body)+POST).encode(),HOST.replace("COUNT",str(len(words))).encode()


def run(folder,source_c,assembly,inputs):
    (folder/"native.c").write_bytes(source_c)
    (folder/"cases.s").write_bytes(assembly)
    subprocess.run(["/usr/bin/clang","-O0","-Wl,-reproducible","native.c","cases.s","-o","native"],
                   check=True,cwd=folder)
    exe = folder.resolve()/"native"
    r = subprocess.run([exe],cwd=folder,input=inputs,capture_output=True,timeout=120)
    check(not r.returncode and not r.stderr,f"hardware comparison {r.returncode} {r.stderr[:200]!r}")
    return r.stdout,digest(exe.read_bytes())
