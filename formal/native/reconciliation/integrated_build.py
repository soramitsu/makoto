"""Materialize, compile and verify the combined Armv9.4-A and Sail 0.19 repairs."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import feature_trials as shifts
import effect_mops as mops
from open_operands import abi, check, read
from operand_proofs import digest, serialized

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
    exe = folder/"trial"
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp.resolve()/"include",*flags,"trial.c",*SOURCES,"armv9.o",
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o","trial"],cwd=folder,check=True)
    return exe.resolve()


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


if __name__=="__main__":
    main()
