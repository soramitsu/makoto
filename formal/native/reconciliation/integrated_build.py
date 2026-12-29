"""Materialize, compile and verify the combined Armv9.4-A and Sail 0.19 repairs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import terminal_boot as shifts
import effect_mops as mops
from execution_dimensions import abi, check, read
from operand_proofs import digest, serialized, publish, run_checker

MODEL = "a743e9631c37fe596d7ae91a8286aed38433edb5f9603cbe152d11b3e481da09"
OBJECT = "23ad1b4765a49d5b81f92d68b976d64802c6f287a47313f127054f5d17f7f3b9"
RUNTIME = shifts.reset.NEW_RUNTIME | {"sail.c":shifts.SHIFT_FIXED}
MAIN = b"""extern int armv9main(int, char **);
int main(int argc, char **argv) { return armv9main(argc, argv); }
"""
SOURCES = ["elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]


def original(arm):
    return read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)


def choices(model):
    check(digest(model)==abi.dec.MODEL,"expected the repaired dispatch translation")
    spans = abi.census.index(model)
    diff,pin,definitions = mops.patches(model,spans)
    check(pin==MODEL,"choice policy drift")
    # Replace just the two definitions, preserving headers, generated
    # names, call sites, memory primitives and both startup/finish routines.
    replacements = []
    for name,body in zip(mops.CHOICES,definitions,strict=True):
        region = spans[name]
        check(body.count("new_"+name)==1,"ambiguous replacement")
        replacements.append((region.start,region.stop,body.replace("new_"+name,name).encode()))
    for start,end,body in sorted(replacements,reverse=True):
        model = model[:start]+body+model[end:]
    check(digest(model)==MODEL,"wrong integrated model")
    return model,diff


def inputs(packet,arm):
    model,diff = choices(original(arm))
    files = shifts.library(packet)
    patch = shifts.shift_runtime("patch",files["sail.c"])
    files["sail.c"] = shifts.shift_runtime("repair",files["sail.c"])
    check({k:digest(v) for k,v in files.items()}==RUNTIME,"wrong runtime")
    return model,files,{"choices.patch":diff,"arith-shiftr.patch":patch}


def load(build):
    return (read(build/"armv9.c",512<<20,MODEL),
            {name:read(build/"lib"/name,1<<20,pin) for name,pin in RUNTIME.items()},
            read(build/"armv9.o",128<<20,OBJECT))


def link(folder,gmp,driver,obj,files,flags=(),*,policy=False):
    """Use the same complete object and runtime sources in every native trial."""
    import integrated_policy
    pin = integrated_policy.OBJECT if policy else OBJECT
    check(digest(obj)==pin and {k:digest(v) for k,v in files.items()}==RUNTIME,
          "mixed or stale joint link")
    for name,data in files.items():
        (folder/name).write_bytes(data)
    (folder/"trial.c").write_bytes(driver)
    (folder/"armv9.o").write_bytes(obj)
    return link_trial(folder,gmp,flags,"trial")


def link_trial(folder,gmp,flags,output):
    """Link staged sources after the caller has checked the complete input set."""
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp.resolve()/"include",*flags,"trial.c",*SOURCES,"armv9.o",
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o",output],cwd=folder,check=True)
    return (folder/output).resolve()


def compile_model(folder,gmp,model,files,*,policy=False):
    import integrated_policy
    pin = integrated_policy.OBJECT if policy else OBJECT
    check(digest(model)==(integrated_policy.MODEL if policy else MODEL),"wrong build source")
    folder.mkdir()
    (folder/"armv9.c").write_bytes(model)
    lib = folder/"lib"
    lib.mkdir()
    for name,data in files.items():
        (lib/name).write_bytes(data)
        if name.endswith(".h"):
            (folder/name).write_bytes(data)
    subprocess.run(["/usr/bin/clang","-I",gmp.resolve()/"include","-DHAVE_SETCONFIG","-O0",
                    "-w","-Dmain=armv9main","-c","armv9.c"],cwd=folder,check=True)
    obj = read(folder/"armv9.o",128<<20,pin)
    with TemporaryDirectory() as tmp:
        exe = link(Path(tmp),gmp,MAIN,obj,files,policy=policy)
        raw = exe.read_bytes()
    target = folder/"armv9"
    target.write_bytes(raw)
    target.chmod(0o755)
    return digest(raw)


EXECUTABLE = "8e340d51fd53b32e3cf56100be049d98809849f30561e71d2a529f56e3f2f7db"
REPORT = "771ef8c65ae859a52fbe6a0d35314f926ad51bad72503418b211e9a93426e8c3"


def unchanged(old,model):
    """Check all interstitial bytes as well as generated procedure bodies."""
    before,after = map(abi.census.index,(old,model))
    check(list(before)==list(after),"changed generated symbol inventory")
    pos = end = 0
    changed = {}
    for name,b in before.items():
        a = after[name]
        check(old[pos:b.start]==model[end:a.start],"unexpected edit before "+name)
        if old[b]!=model[a]:
            changed[name] = [digest(old[b]),digest(model[a])]
        pos,end = b.stop,a.stop
    check(old[pos:]==model[end:] and set(changed)==set(mops.CHOICES),"wrong edits")
    callers = {key:[name for name,s in after.items()
                    if name!=key and (key+"(").encode() in model[s]] for key in changed}
    check(set(callers[mops.CHOICES[0]])==set(mops.TARGETS[:2]) and
          set(callers[mops.CHOICES[1]])==set(mops.TARGETS[2:]),"unexpected choice callers")
    return dict(functions=len(before),changed=changed,callers=callers)


def verify_folder(folder,model,files):
    c,runtime,_ = load(folder)
    check(c==model and runtime==files,"staged input drift")
    for name,data in files.items():
        if name.endswith(".h"):
            check(read(folder/name,1<<20)==data,"changed build header")
    read(folder/"armv9",128<<20,EXECUTABLE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","build","gmp"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = parser.parse_args()
    model,files,items = inputs(a.packet,a.arm)
    comparison = unchanged(original(a.arm),model)
    if a.out:
        check(a.build and a.gmp,"specify a fresh --build and --gmp")
        check(not a.out.exists() and not a.build.exists(),"use new folders")
        exe = compile_model(a.build,a.gmp,model,files)
        check(exe==EXECUTABLE,"unexpected full link "+exe)
        verify_folder(a.build,model,files)
        smoke = subprocess.run([(a.build/"armv9").resolve(),"--help"],check=True,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=30)
        output = smoke.stdout
    else:
        if a.build:
            verify_folder(a.build,model,files)
        output = read(a.archive/"help.txt",1<<16)
    check(digest(output)=="88431e70b862a9aaffd1c31726f77d98427abca07b5a87a5df403d7dee7413c0",
          "wrong emulator interface")
    items.update({"main.c":MAIN,"help.txt":output})
    manifest = dict(original=abi.dec.MODEL,originalRuntime=shifts.SHIFT_BASE,model=MODEL,
                    executable=EXECUTABLE,object=OBJECT,runtime=RUNTIME,comparison=comparison,
                    files={name:digest(v) for name,v in items.items()})
    items["report.json"] = serialized(manifest)
    pin = digest(items["report.json"])
    print("Joint build",pin,comparison["functions"],"generated definitions",flush=True)
    check(pin==REPORT,"different integrated build report")
    if a.out:
        a.out.mkdir()
        for k,v in items.items():
            (a.out/k).write_bytes(v)
    else:
        check({p.name for p in a.archive.iterdir()}==items.keys(),"wrong build inventory")
        for k,v in items.items():
            check(read(a.archive/k,1<<20)==v,"changed "+k)


TRIALS = "reconciliation/joint_trials"
TRIAL_REPORT = "ccdbdfaf031df391f33ec733774bd873c4e69dc8074409043f87104692d5dcf5"
POLICY_TRIAL_REPORT = "5c876e10b264d579dc739a4136998f0489025f3c042867c1dc67545b3001edd8"


def trial_case(stage, requests, metadata, *files, templates=()):
    paths = [Path(__file__).with_name("joint_trials")/(k+".c.in") for k in templates]
    raw = run_checker(TRIALS,[stage],[serialized(metadata),*files],trailing=paths)
    framing,body = raw.split(b"\n",1)
    coverage,n = json.loads(framing)
    check(0<n<len(body),"trial framing")
    return "a32" if stage=="exception" else stage,body[n:],requests,body[:n],coverage


def trial_suites(a,model,rules=None):
    """Regenerate independent requests, oracles and observations for joint_trials."""
    import execution_dimensions as dims
    import effect_a32 as a32
    import effect_ranges as ranges
    import effect_vector as vector
    import effect_search as search
    import inner_effects as count
    if rules is not None:
        import integrated_policy
        _,sail = integrated_policy.source(a.packet)
        enums = [abi.compare_enum(k,sail,model.decode()) for k in ("Unpredictable","Constraint")]
        yield trial_case("policy",b"",[*enums,rules],templates=["Policy"])
    _,data = dims.pinned(a.inner/"effects",count.REPORT)
    rows = json.loads(data["rows.json"])
    driver = count.harness(model,rows,json.loads(data["calls.json"]))
    raw,expected,groups = count.cases(rows,json.loads(data["counts.json"]))
    count.checked_traps(data["traps.bin"])
    yield trial_case("count",raw,[len(rows),groups],driver,expected,data["effects.c"],
                     data["traps.bin"],data["observed.bin"])
    for stage in ("vector","predicate","remaining"):
        pin = vector.REPORT if stage=="vector" else vector.STAGES[stage]["report"]
        _,data = dims.pinned(a.effects/stage,pin)
        rows = json.loads(data["rows.json"])
        driver = vector.trial_harness(stage,model,rows)
        raw,expected,labels = vector.trial_records(stage,rows)
        if stage=="vector":
            _,data = dims.pinned(a.effects/"vector-native",vector.TRIAL_REPORT)
            denied = data["traps.bin"]
        else:
            denied = data["denied.bin"]
        vector.verify(stage,labels,expected,data["observed.bin"],denied)
        yield trial_case(stage,raw,[len(rows),len(labels)],driver,expected,data["driver.c"],denied)
    _,data = dims.pinned(a.effects/"search",search.REPORT)
    _,forms = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sig = json.loads(forms["signatures.json"])[search.TARGET]
    driver = search.trial_harness(model,sig)
    raw,expected,_ = search.records(sig["finite"])
    observed = data["observed.bin"]
    vector.native("verify-predicate",[1,5120],expected,observed[672:],observed[:672])
    yield trial_case("search",raw,{},driver,observed,data["driver.c"])
    _,data = dims.pinned(a.effects/"a32",a32.REPORT)
    rows = json.loads(data["rows.json"])
    driver = a32.trial_harness(model,rows)
    raw,expected,results,details = a32.trial_cases(rows,"clamped")
    labels = serialized(details)
    check(a32.trial("compare",labels,data["clamped.bin"],expected)==b"ok","A32 observations")
    if rules is None:
        yield trial_case("a32",raw,results,driver,expected,data["trial.c"])
    else:
        yield trial_case("exception",raw,results,driver,expected,data["trial.c"],labels,model,
                         templates=["Trap","Denied"])
    _,data = dims.pinned(a.effects/"ranges",ranges.REPORT)
    raw,expected,_,inside,outside = ranges.conversion_trials(data["patterns.json"])
    yield trial_case("lp64",raw,dict(inside=inside,outside=outside),
                     (ranges.CONVERSIONS/"trial.c.in").read_bytes(),expected)


def trials(second):
    """Replay joint execution suites or link them against a fresh verified build."""
    import integrated_policy as policy
    p = argparse.ArgumentParser(description=trials.__doc__)
    for name in ("packet","arm","effects","inner","build","gmp"):
        p.add_argument("--"+name,type=Path,required=name not in ("build","gmp"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    if second:
        model,files,_,rules = policy.inputs(a.packet,a.arm)
        parents = dict(build=policy.REPORT,previous=TRIAL_REPORT)
        pin = POLICY_TRIAL_REPORT
    else:
        model,files,_ = inputs(a.packet,a.arm)
        parents = dict(build=REPORT,model=MODEL,object=OBJECT,runtime=RUNTIME)
        rules,pin = None,TRIAL_REPORT
    if a.out:
        check(a.build and a.gmp,"need --build and --gmp")
        if second:
            obj = policy.verify_folder(a.build,model,files)
        else:
            verify_folder(a.build,model,files)
            obj = read(a.build/"armv9.o",128<<20,OBJECT)
    else:
        saved = json.loads(read(a.archive/"report.json",1<<20,pin))
    rows = {}
    for name,driver,raw,expected,coverage in trial_suites(a,model,rules):
        if a.out:
            with TemporaryDirectory() as td:
                exe = link(Path(td),a.gmp,driver,obj,files,policy=second)
                binary = digest(exe.read_bytes())
                run = subprocess.run([exe],input=raw,capture_output=True,timeout=240,cwd=td,check=True)
            args,extra = ["run",binary],[run.stdout,run.stderr]
        else:
            args,extra = ["replay",saved["trials"][name]["binary"]],[]
        rows[name] = json.loads(run_checker(TRIALS,args,[driver,raw,expected,serialized(coverage),*extra]))
        print(name,coverage,flush=True)
    report = run_checker(TRIALS,["seal-policy" if second else "seal"],[serialized(parents),serialized(rows)])
    print("Policy trials" if second else "Integrated trials",digest(report))
    publish(a,pin,{"report.json":report})


if __name__=="__main__":
    if sys.argv[1:2] in (["--trials"],["--policy-trials"]):
        trials(sys.argv.pop(1)=="--policy-trials")
    else:
        main()
