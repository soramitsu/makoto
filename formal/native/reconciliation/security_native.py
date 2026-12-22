"""Differential control over a pinned slice of the generated C.

Use unmodified routine bodies and the shipped Sail + GMP runtime, including
the process exit at each failed assertion. Restart immediately after the
failed index. The test is separate from both the explorer and Lean.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from . import security_paths as paths
    from . import regenerated_projection as existing
else:
    import security_paths as paths
    import regenerated_projection as existing

registers, check = paths.registers, paths.check
pin = registers.census.pin
RUNTIME = {**registers.register_runtime.INPUTS,
           "sail_failure.h":"6efe77b0649475421578068a22b40807af896281233e12a0a02c9061b3bdaaf4"}
EXTRAS = ("z_get_SCR_EL3_Type_RW", "z_get_HCR_EL2_Type_RW")
SUPPORT = ("znum_of_Feature","zIsFeatureImplemented","zHaveEL","zHaveAArch64",
           "zHaveVirtHostExt","zHaveSecureEL2Ext","zMk_SCRType","zSCR_GEN_read",
           "z_get_SCRType_NS","z_get_SCR_EL3_Type_EEL2","z_get_HCR_EL2_Type_E2H",
           "z_get_HCR_EL2_Type_TGE","zIsSecureEL2Enabled","zEL2Enabled")
DRIVER = r"""
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  setup_library();
  create_letbind_55(); create_letbind_56(); create_letbind_57(); create_letbind_58();
  startup_zIsFeatureImplemented(); startup_zSCR_GEN_read();
  bool bits[258] = {false};
  zFeatureImpl = (zz5vecz8z5boolz9){258, bits};
  for (int i = atoi(argv[1]); i < 4096; ++i) {
    zPSTATE.zEL = i & 3;
    bits[232] = (i >> 2) & 1;
    bits[117] = (i >> 3) & 1;
    for (int j = 4; j <= 7; ++j) bits[j] = (i >> j) & 1;
    zSCR_EL3.zbits = ((uint64_t)((i >> 8) & 1) << 62) |
                     ((uint64_t)((i >> 9) & 1)) |
                     ((uint64_t)((i >> 10) & 1) << 18);
    zSCR.zbits = (i >> 11) & 1;
    int two = zELUsingAArch32(zEL2);
    int three = zELUsingAArch32(zEL3);
    int enabled = zEL2Enabled(UNIT);
    int generic = z_get_SCRType_NS(zSCR_GEN_read(UNIT));
    printf("%d %d %d %d %d ", i, two, three, generic, enabled);
    fflush(stdout);
    int state = zCurrentSecurityState(UNIT);
    printf("%d\n", state);
  }
  finish_zSCR_GEN_read(); finish_zIsFeatureImplemented();
  kill_letbind_58(); kill_letbind_57(); kill_letbind_56(); kill_letbind_55();
  cleanup_library();
  return 0;
}
"""


def compile_unit(model, code, record):
    spans = registers.census.index(model)
    base = registers.c_parts(model)
    check(registers.hashes(base)==record["registers"]["generated_sha256"],"unbound C support")
    parts = {k:base[k] for k in (
        "Feature","SecurityState","type SCRType","type SCR","type SCR_EL3","type HCR_EL2",
        "EL0","EL1","EL2","EL3","register SCR","register SCR_EL3","register HCR_EL2",
        "storage type","storage","vector",
        *(prefix+" "+fn for fn in ("zIsFeatureImplemented","zSCR_GEN_read")
          for prefix in ("globals","startup","finish")))}
    for k in (paths.PAIR,"ProcState","PSTATE"):
        check(model.count(("\n"+code[k]+"\n").encode()) == 1,"bad native declaration "+k)
        parts[k] = code[k]
    funcs = {k:base[k] for k in SUPPORT}
    funcs.update({k:model[spans[k]].decode() for k in EXTRAS})
    funcs.update({k:code[k] for k in paths.GETTERS})
    funcs.update({"z"+k:code[k] for k in paths.ROUTINES})
    for k,text in funcs.items():
        check(text==model[spans[k]].decode(),"different native body "+k)
    prototypes = [body.split("{",1)[0].strip()+";" for body in funcs.values()]
    text = "\n".join(['#include "sail.h"','#include "sail_failure.h"',*parts.values(),
                      *prototypes,*funcs.values(),DRIVER])
    return text.encode(),registers.hashes(funcs)


def expectations(trees, i):
    rme,sel2,nse,ns,eel2,legacy = [(i>>j)&1 for j in (2,3,8,9,10,11)]
    generic = ns if i & 240 else legacy
    enabled = generic or (sel2 and eel2)
    facts = dict(pstate=i%4,rme=rme,sel2=sel2,nse=nse,ns=ns,legacy=legacy,generic=generic,enabled=enabled)
    def evaluate(branch):
        while isinstance(branch,list):
            branch = branch[1+facts[branch[0]]]
        return branch
    m = ["mode64","mode32"]
    fields = [i,m.index(evaluate(trees["el2"])),m.index(evaluate(trees["el3"])),generic,enabled]
    return " ".join(map(str,fields))+" ", evaluate(trees["current"])


def compare(exe, result):
    states = [paths.TAGS[k] for k in registers.ENUMS["SecurityState"]]
    locations = {"invalidTag":result["locations"]["Unreachable"],
                 "disabled":result["locations"]["SecurityStateAtEL"]}
    i,counts,transcript = 0,Counter(),sha256()
    while i < 4096:
        run = subprocess.run([exe,str(i)],capture_output=True,timeout=15)
        check(run.returncode in (0,1) and run.stdout,"unexpected native exit")
        transcript.update(run.stdout)
        transcript.update(run.stderr)
        rows = run.stdout.decode().splitlines(keepends=True)
        for j,row in enumerate(rows):
            check(i < 4096, "excess native output")
            prefix,expected = expectations(result["sail"],i)
            if expected in locations:
                check(j==len(rows)-1 and run.returncode==1 and row==prefix and
                      run.stderr.decode()=="Assertion failed: "+locations[expected]+"\n",
                      "wrong assert at input "+str(i))
            else:
                check(row==prefix+str(states.index(expected))+"\n","wrong native result "+str(i))
                if j == len(rows)-1:
                    check(run.returncode==0 and not run.stderr and i==4095, "incomplete native table")
            counts[expected] += 1
            i += 1
    check(set(counts)=={*locations,*states},"missing native outcome")
    return dict(cases=i,results=dict(counts),transcript_sha256=transcript.hexdigest())


def execute(model, src, library, record, result, compiler, gmp):
    check(sha256(model).hexdigest()==existing.MODEL and
          registers.hashes(src)==result["generated_sha256"],"native inputs must be pinned")
    unit,functions = compile_unit(model,src,record)
    with tempfile.TemporaryDirectory() as directory:
        d = Path(directory)
        for name,expected in RUNTIME.items():
            (d/name).write_bytes(pin.read(library/name,1<<20,expected))
        (d/"check.c").write_bytes(unit)
        opts = ["-std=gnu11","-O1","-fno-strict-aliasing","-Wall","-Wno-unused-function",
                "-Wno-unused-label","-Wno-unused-variable","-Wno-unused-but-set-variable"]
        if gmp:
            opts.extend(["-I"+str(gmp/"include"),"-L"+str(gmp/"lib")])
        args = [compiler,*opts,"check.c","sail.c","sail_failure.c","-lgmp","-lm","-o","check"]
        run = subprocess.run(args,cwd=d,capture_output=True,timeout=120)
        check(run.returncode==0,"native control failed: "+run.stderr.decode()[:2600])
        return dict(functions=functions,runtime=RUNTIME,unit_sha256=sha256(unit).hexdigest(),
                    **compare(d/"check",result))
