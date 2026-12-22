"""Replay the joint suites and observe constrained AArch32 exception returns."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import integrated_policy as policy
import integrated_trials as joint
from open_operands import abi, check, dims, read
from operand_proofs import digest, serialized

REPORT = "5c876e10b264d579dc739a4136998f0489025f3c042867c1dc67545b3001edd8"

TRAP = r"""
extern unit zALUExceptionReturn(uint64_t);
extern struct zexception *current_exception;
extern sail_string *throw_location;
static int returns(unsigned n, uint32_t *a, sail_int amount) {
    /* EL0 User, EL1 System, and EL2 Hyp (the higher priority throw). */
    const unsigned modes[] = {16,31,26};
    uint64_t registers[31], pc=z_PC;
    for (int j=0;j<31;j++) registers[j]=*gprs[j];
    for (unsigned el=0;el<3;el++) {
        zPSTATE.zM=modes[el];
        zPSTATE.zEL=el;
        struct zProcState before=zPSTATE;
        const char *loc=el==2 ? "src/v8_base.sail:42341.8-42341.32"
                              : "src/v8_base.sail:42347.14-42347.38";
        if (have_exception) return 33;
        /* This platform only has AArch32 at EL0. Exercise the two other
           helper branches directly, without fabricating valid callers. */
        unit result=el==0 ? apply(n,a,amount) : zALUExceptionReturn((uint32_t)pc);
        if (result!=UNIT || !have_exception ||
            !current_exception || current_exception->kind!=Kind_zError_Undefined ||
            current_exception->variants.zError_Undefined!=UNIT) return 20+el;
        if (!throw_location || !*throw_location || strcmp(*throw_location,loc)) return 23+el;
        if (z__BranchTaken || z_PC!=pc || memcmp(&before,&zPSTATE,sizeof before)) return 26+el;
        for (int j=0;j<31;j++) if (registers[j]!=*gprs[j]) return 29+el;
        if (fputc(current_exception->kind,stdout)==EOF) return 32;
        have_exception=false;
    }
    return 0;
}
"""


def exception_driver(model,driver):
    start = model.index(b"\nenum kind_zexception {")
    end = model.index(b"\nstatic void CREATE(zexception)",start)
    check(b"Kind_zError_See, Kind_zError_Undefined, Kind_zError_Unpredictable" in model[start:end],
          "exception order")
    before = driver.index(b"/* The concrete User-mode")
    after = driver.index(b"int main(void)")
    driver = driver[:before]+model[start:end]+TRAP.encode()+driver[after:]
    deny = driver.index(b"        if (deny) {")
    normal = driver.index(b"        if (apply(which",deny)
    return driver[:deny]+b"""        if (deny) {
            if (deny!=1) return 13;
            int code=returns(which,args,amount);
            if (code) return code;
            continue;
        }
"""+driver[normal:]


def suites(a,model,rules):
    _,sail = policy.source(a.packet)
    keys,choices = [abi.compare_enum(k,sail,model.decode()) for k in ("Unpredictable","Constraint")]
    enums = ["enum z"+k+" { "+", ".join(map(abi.encode,values))+" };"
             for k,values in [("Unpredictable",keys),("Constraint",choices)]]
    driver = """#include "sail.h"
#include <stdio.h>
"""+ "\n".join(enums) + """
extern enum zConstraint zConstrainUnpredictable(enum zUnpredictable);
extern void model_init(void);
extern void model_fini(void);
extern bool have_exception;
int main(void) {
    model_init();
    for (int i=0;i<COUNT;i++) {
        if (fputc(zConstrainUnpredictable((enum zUnpredictable)i),stdout)==EOF || have_exception)
            return 10;
    }
    model_fini();
    return fflush(stdout)!=0;
}
""".replace("COUNT",str(len(keys)))
    expected = bytes(choices.index(rules.get(key,policy.FALLBACK)) for key in keys)
    yield "policy",driver.encode(),b"",expected,dict(keys=len(keys),changed=len(rules))
    for name,driver,raw,expected,coverage in joint.suites(a,model):
        if name=="a32":
            _,data = dims.pinned(a.effects/"a32",joint.a32.REPORT)
            _,_,_,details = joint.a32.trials.cases(json.loads(data["rows.json"]),True)
            positions = [i for i,_,_,route in details if route=="blocked"]
            check(len(positions)==28 and all(expected[i]==1 for i in positions),"blocked locations")
            for i in reversed(positions):
                expected = expected[:i]+b"\6\6\6"+expected[i+1:]
            driver = exception_driver(model,driver)
            coverage.pop("blocked")
            coverage.update(user=28,systemHelper=28,hypHelper=28)
        yield name,driver,raw,expected,coverage


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","effects","inner","build","gmp"):
        p.add_argument("--"+name,type=Path,required=name not in ("build","gmp"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    model,files,_,rules = policy.inputs(a.packet,a.arm)
    if a.out:
        check(a.build and a.gmp,"need --build and --gmp")
        obj = policy.verify_folder(a.build,model,files)
    else:
        saved = json.loads(read(a.archive/"report.json",1<<20,REPORT))
    trials = {}
    for name,driver,raw,expected,coverage in suites(a,model,rules):
        if a.out:
            with TemporaryDirectory() as td:
                exe = joint.build.link(Path(td),a.gmp,driver,obj,files,policy=True)
                binary = digest(exe.read_bytes())
                run = subprocess.run([exe],input=raw,capture_output=True,timeout=240,cwd=td)
                check(run.returncode==0 and run.stdout==expected and not run.stderr,
                      f"wrong native {name} status {run.returncode} at {len(run.stdout)} {run.stderr[:128]}")
        else:
            binary = saved["trials"][name]["binary"]
        trials[name] = dict(driver=digest(driver),input=digest(raw),output=digest(expected),
                            binary=binary,coverage=coverage,bytes=len(expected))
        print(name,coverage,flush=True)
    report = serialized(dict(build=policy.REPORT,previous=joint.REPORT,trials=trials))
    print("Policy trials",digest(report))
    check(digest(report)==REPORT,"different policy trial report")
    if a.out:
        a.out.mkdir()
        (a.out/"report.json").write_bytes(report)
    else:
        check(list(a.archive.iterdir())==[a.archive/"report.json"] and
              read(a.archive/"report.json",1<<20)==report,"trial archive drift")


if __name__=="__main__":
    main()
