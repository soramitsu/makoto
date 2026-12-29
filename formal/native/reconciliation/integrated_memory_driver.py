"""Boot the combined model twice, once with a passive byte-access observer."""
import subprocess
from threading import get_ident

import integrated_build as build
import thumb_reset
from execution_dimensions import check
from operand_proofs import digest

CONTROL = """#include "sail.h"
#include "rts.h"
#include <stdio.h>
#include <stdlib.h>
"""

DRIVER = r"""
static unsigned step;
static FILE *events;
static void emit(unsigned kind, uint64_t a, uint64_t v) {
    uint64_t row[] = {step, kind, a, v};
    if (step && (!events || fwrite(row,sizeof row,1,events)!=1)) exit(11);
}
void observe_byte(uint64_t a, uint64_t v, bool wr) {
    emit(wr, a, v);
}
void observe_tag(uint64_t a, bool v, bool wr) {
    emit(2+wr, a, v);
}

static uint64_t pa(unsigned offset) {
    return offset < 256 ? 0x1fc0 + offset : (1ULL << 56) - 288 + offset;
}
static void snapshot(void) {
    struct zProcState p = zPSTATE;
    if (have_exception || !mpz_fits_ulong_p(zSEE)) exit(12);
    uint64_t row[] = {
        z_PC, z__ThisInstr, mpz_get_ui(zSEE), p.zN*8 + p.zZ*4 + p.zC*2 + p.zV,
        p.zEL, p.zSP, p.znRW, zESR_EL3.zbits, zFAR_EL3, zELR_EL3,
        zSPSR_EL3.zbits, have_exception,
        REGS
    };
    uint8_t values[288+18];
    for (unsigned j=0;j<288;++j) values[j] = read_mem(pa(j));
    for (unsigned j=0;j<18;++j) values[288+j] = read_tag_bool(pa(j*16));
    if (fwrite(row,sizeof row,1,stdout)!=1 || fwrite(values,sizeof values,1,stdout)!=1)
        exit(13);
}
int main(int argc, char **argv) {
    if (argc == 2) {
        events = fopen(argv[1],"wbx");
        if (!events) return 14;
    } else if (argc != 1) return 15;
    uint32_t option, count, code[20];
    uint8_t seed[288+18];
    if (fread(&option,4,1,stdin)!=1 || fread(&count,4,1,stdin)!=1 ||
        option < 1 || option > 2 || !count || count > 20 ||
        fread(code,4,count,stdin)!=count || fread(seed,sizeof seed,1,stdin)!=1 ||
        fgetc(stdin)!=EOF || ferror(stdin)) return 16;
    model_init();
    if (option == 2) {
        sail_int arg;
        mpz_init_set_ui(arg,2);
        z__SetConfig("cpu.cpy_mops_option",arg);
        z__SetConfig("cpu.cpyf_mops_option",arg);
        z__SetConfig("cpu.set_mops_option",arg);
        z__SetConfig("cpu.setg_mops_option",arg);
        mpz_clear(arg);
    }
    z__InitSystem(UNIT);
    if (!zHaveFeatMOPS(UNIT) || !zHaveMTEExt(UNIT) ||
        zCPYOptionA(UNIT)!=(option==1) || zCPYFOptionA(UNIT)!=(option==1) ||
        zSETOptionA(UNIT)!=(option==1) || zSETGOptionA(UNIT)!=(option==1)) return 17;
    for (unsigned j=0;j<count;++j)
        for (unsigned b=0;b<4;++b) write_mem(4*j+b,(code[j]>>(8*b))&255);
    for (unsigned j=0;j<288;++j) write_mem(pa(j),seed[j]);
    for (unsigned j=0;j<18;++j) write_tag_bool(pa(j*16),seed[288+j]);
    snapshot();
    for (unsigned j=0;j<count;++j) {
        step=j+1;
        zstep_model(UNIT);
        step=0;
        snapshot();
    }
    model_fini();
    if ((events && fclose(events)) || fflush(stdout)) return 18;
    return 0;
}
"""


def source(model):
    declarations = ["uint64_t zR"+str(i)+";" for i in range(2,31)]
    declarations += [f"bool z{s}(unit);" for s in
                     ("CPYOptionA","CPYFOptionA","SETOptionA","SETGOptionA","HaveFeatMOPS","HaveMTEExt")]
    declarations += ["unit z__SetConfig(const_sail_string, sail_int);"]
    for line in declarations:
        check(("\n"+line+"\n").encode() in model,"ABI "+line)
    abi = thumb_reset.abi(model)+"".join("extern "+s+"\n" for s in declarations)
    regs = ", ".join("zR"+str(i) for i in range(31))
    return (CONTROL+abi+DRIVER.replace("REGS",regs)).encode()


def instrument(rts):
    code = rts
    for ty,signature in ((b"void ",b"write_mem(uint64_t address, uint64_t byte)"),
                         (b"uint64_t ",b"read_mem(uint64_t address)"),
                         (b"unit ",b"write_tag_bool(const uint64_t address, const bool tag)"),
                         (b"bool ",b"read_tag_bool(const uint64_t address)")):
        check(code.count(ty+signature)==1,"ambiguous runtime access")
        code = code.replace(ty+signature,b"static "+ty+b"observed_"+signature)
    return code+br"""
extern void observe_byte(uint64_t, uint64_t, bool);
void write_mem(uint64_t address, uint64_t byte) {
    observed_write_mem(address, byte);
    observe_byte(address,byte,true);
}
uint64_t read_mem(uint64_t address) {
    uint64_t res = observed_read_mem(address);
    observe_byte(address,res,false);
    return res;
}
extern void observe_tag(uint64_t, bool, bool);
unit write_tag_bool(const uint64_t address, const bool tag) {
    unit res = observed_write_tag_bool(address,tag);
    observe_tag(address,tag,true);
    return res;
}
bool read_tag_bool(const uint64_t address) {
    bool res = observed_read_tag_bool(address);
    observe_tag(address,res,false);
    return res;
}
"""


def link(folder,gmp,driver,obj,files,observer,*,policy=False):
    clean = build.link(folder,gmp,driver,obj,files,policy=policy)
    clean.rename(folder/"clean")
    check(observer==instrument(files["rts.c"]),"observer drift")
    (folder/"rts.c").write_bytes(observer)
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp.resolve()/"include","trial.c",*build.SOURCES,"armv9.o",
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o","monitored"],cwd=folder,check=True)
    return {name:digest((folder/name).read_bytes()) for name in ("clean","monitored")}


def run(folder,raw):
    dest = folder/f"events-{get_ident()}"
    def call(name,*args):
        cmd = [str(folder/name),*args]
        p = subprocess.run(cmd,input=raw,cwd=folder,capture_output=True,timeout=5)
        check(not p.returncode and not p.stderr,f"{name} {p.returncode} {p.stderr[:160]!r}")
        return p.stdout
    observed = call("monitored",str(dest))
    clean = call("clean")
    check(clean==observed,"different architectural observations")
    events = dest.read_bytes()
    dest.unlink()
    return clean,events
