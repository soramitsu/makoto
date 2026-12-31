#!/usr/bin/env python3
"""Recover Arm security decisions from the pinned Sail and C sources.

A cold run executes the selected generated C with its Sail runtime and
checks the address-only Lean import closure. Use --bundle for the offline
check of previously issued evidence. Never execute code from that directory.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import regenerated_projection as existing
    from . import security_paths as paths
else:
    import regenerated_projection as existing
    import security_paths as paths

HERE = Path(__file__).resolve().parent
registers = paths.registers
pin = registers.census
check, digest, canonical = existing.check, existing.digest, existing.canonical
MANIFEST = "ba8dd0cd3b4af262335a43e43a45af84afd43dd1cc3c78ddafdd8178bde42544"

READER_TABLE = "81ceffd2fdadcca187db092ce2445a4b5544c334bebfb5ebfe27b983e3313679"

OLD = ("AddressFlow","AddressInstances","EmulatorCallbacks","EmulatorReadback",
       "AddressContext","AddressRegisters","ContextTables","RegisterTables")
NEW = {
    "ArmSecurity": ("mode decision genericExact enabledExact observeExact exact errorExact","1133331"),
    "ArmSecurityEffects": ("flags modeRoute enableRoute banks noExtra first needed noLater","11112233"),
    "ArmSecurityFlow": ("hostValue routing status quiet normalFold failureFirst paired noEffects "
                        "abort mustEnter agreement readback","121322332133"),
    "SecurityTables": ("fromSail fromC feature wrongNSE missingRead wrongState values monitored "
                       "closed physicalRun outcome negative positive counterexample","11111133333113"),
}
MODULES = (*OLD,*NEW)
GENERATED = ("AddressInstances","EmulatorReadback","ContextTables","RegisterTables","SecurityTables")
READERS = ("security_paths","security_replay","vector_sail",
           "regenerated_tokens","regenerated_binding","regenerated_projection","decode_syntax",
           "translation_flow","translation_registers",
           "translation_context")
OPTIONS = ("-j1","-s262144","-DautoImplicit=false","-DwarningAsError=true")


RUNTIME = {**registers.RUNTIME_INPUTS,
           "sail_failure.h":"6efe77b0649475421578068a22b40807af896281233e12a0a02c9061b3bdaaf4"}


def trial(mode, *args):
    inputs = [arg if isinstance(arg,bytes) else registers.encoded(arg) for arg in args]
    return json.loads(registers.run_checker("reconciliation/security_trials", [mode], inputs))


def fixture(name):
    return pin.read(HERE/"security_trials"/name,1<<20)


def execute(model, code, library, obs, result, compiler, gmp):
    check(digest(model)==existing.MODEL,"native inputs must be pinned")
    data = dict(registers=registers.c_parts(model),observed=code,
                register_digests=obs["registers"]["generated_sha256"],
                observed_digests=result["generated_sha256"])
    control = trial("unit",data,fixture("components.json"),model,fixture("control.c.in"))
    unit = control["unit"].encode()
    with TemporaryDirectory() as directory:
        work = Path(directory)
        for name,expected_hash in RUNTIME.items():
            (work/name).write_bytes(pin.read(library/name,1<<20,expected_hash))
        (work/"check.c").write_bytes(unit)
        opts = ["-std=gnu11","-O1","-fno-strict-aliasing","-Wall","-Wno-unused-function",
                "-Wno-unused-label","-Wno-unused-variable","-Wno-unused-but-set-variable"]
        if gmp:
            opts.extend(["-I"+str(gmp/"include"),"-L"+str(gmp/"lib")])
        args = [compiler,*opts,"check.c","sail.c","sail_failure.c","-lgmp","-lm","-o","check"]
        run = subprocess.run(args,cwd=work,capture_output=True,timeout=120)
        check(run.returncode==0,"native control failed: "+run.stderr.decode()[:2600])
        observed = []
        for i in trial("starts",result):
            cp = subprocess.run([work/"check",str(i)],capture_output=True,timeout=15)
            observed.append([cp.returncode,cp.stdout.decode(),cp.stderr.decode()])
        return dict(functions=control["functions"],runtime=RUNTIME,unit_sha256=digest(unit),
                    **trial("observe",result,observed))


def exercise(src, code, loc, previous, expected):
    cases = fixture("changes.json")
    replies = []
    for side,key,reader,changed in trial("edits",dict(sail=src,generated=code),cases):
        c = side=="generated"
        parts = (code if c else src) | {key:changed}
        try:
            if reader=="program":
                value,_ = paths.program(parts,c,loc)
            elif reader=="layout":
                value = paths.layout(parts,c,previous["registers"][side]["enumeration"])
            else:
                value = paths.decls(src if c else parts,parts if c else code)
        except ValueError:
            value = None
        replies.append(value)
    return trial("classify",expected,cases,replies)


def malformed(data):
    labels = []
    for key,label,case in trial("malformed",data,fixture("changes.json")):
        try:
            paths.witness(case)
        except ValueError:
            labels.append([key,label])
        else:
            raise ValueError("accepted malformed security evidence")
    return labels


def packet_controls(files, *, current=False):
    names, revised = trial("packet",files["security.json"])
    forged = {**files,"security.json":canonical(revised),
              "SecurityTables.lean":paths.witness(revised).encode()}
    del forged["manifest.json"]
    forged["manifest.json"] = canonical(summary(forged,current=current))
    for name in names:
        try:
            verify(files | {name:files[name]+b" "},current=current)
        except ValueError:
            continue
        raise ValueError("accepted altered file "+name)
    try:
        verify(forged,current=current)
    except ValueError:
        return names+["rehash with missing reads"]
    raise ValueError("accepted unissued program and manifest")


def current_readers():
    result = {}
    for key in READERS:
        data = pin.read(HERE/(key+".py"),1<<20)
        if key == "security_replay":
            # Exclude the two self-referential digest constants.
            pattern = rb'^(MANIFEST|READER_TABLE) = "[a-f0-9]{64}"$'
            data,n = re.subn(pattern,rb'\1 = "<digest>"',data,flags=re.M)
            check(n==2,"missing manifest or reader pin")
        result[key] = digest(data)
    result["core_binding.py"] = digest(pin.read(HERE.parent/"core_binding.py",1<<20))
    for name in ("path_evidence.sh","regenerated_replay.sh","recorder_checks/proofs.json"):
        result[name] = digest(pin.read(HERE/name,1<<20))
    for package,files in (("compiler_views",()),("path_controls",("enter.c",)),("arm_sources",()),("branch_programs",()),
                          ("branch_routes",()),("profiled_branches",()),
                          ("sail_preflight",()),("sail_snapshot",()),("sail_masks",()),("sail_arguments",()),
                          ("hidden_graph",()),("register_paths",("modes.json","library.json")),
                          ("operand_checks",("extensions.json",)),("emulator_readback",("EmulatorReadback.lean.in",)),
                          ("security_trials",("changes.json","components.json","control.c.in"))):
        root = HERE/package
        for path in (root/"Kamotsu.toml",*(root/k for k in files),*sorted((root/"src").rglob("*.mkt"))):
            result[path.relative_to(HERE).as_posix()] = digest(pin.read(path,1<<20))
    return result


def issued_readers():
    """Return the historical identities only after checking every current reader."""
    table = pin.read(HERE/"security_trials/issued-readers.json",1<<18,READER_TABLE)
    return json.loads(existing.tokens.run_checker(existing.tokens.EMISSIONS, ["readers"],
                                                  [table,canonical(current_readers())]))


def checked_manifest(raw, current):
    table = pin.read(HERE/"security_trials/issued-readers.json",1<<18,READER_TABLE)
    action = "current" if current else "issued"
    data = [table,canonical(current_readers()),raw,MANIFEST.encode("ascii")]
    return json.loads(existing.tokens.run_checker(existing.tokens.EMISSIONS,[action],data))


def lean_sources(obs, record):
    src = {k:pin.read(HERE/(k+".lean"),1<<20) for k in MODULES if k not in GENERATED}
    src.update({
        "AddressInstances":existing.translation_flow.witness(obs["address"]).encode(),
        "EmulatorReadback":existing.tokens.emulator_witness(obs["callbacks"]).encode(),
        "ContextTables":registers.context.witness(obs["context"]).encode(),
        "RegisterTables":registers.witness(obs["registers"],obs["context"]).encode(),
        "SecurityTables":paths.witness(record).encode(),
    })
    return {k+".lean":src[k] for k in MODULES}


def expected(key):
    names,levels = NEW[key] if key in NEW else existing.tokens.replay_plan()["extra"][key]
    ns = "ArmSecurity" if key in NEW else key
    suffix = {"0":"does not depend on any axioms",
              "1":"depends on axioms: [propext]",
              "2":"depends on axioms: [propext, Quot.sound]",
              "3":"depends on axioms: [propext, Classical.choice, Quot.sound]"}
    return [f"'NiuePay.{ns}.{k}' {suffix[level]}" for k,level in zip(names.split(),levels,strict=True)]


def cold(src, directory):
    binaries = directory.resolve(strict=True)
    out = {}
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(PATH=str(binaries)+":/usr/bin:/bin",LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
        def run(tool,*args):
            process = subprocess.run([binaries/tool,*args],cwd=work,env=env,timeout=1800,
                                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            check(process.returncode==0,tool+" failed: "+process.stdout.decode()[:2200])
            return process.stdout
        version = run("lean","--version").decode()
        check(version.startswith("Lean (version 4.30.0,") and
              "commit d024af099ca4bf2c86f649261ebf59565dc8c622" in version,"unexpected Lean")
        for k in MODULES:
            name = k+".lean"
            (work/name).write_bytes(src[name])
            lines = run("lean",*OPTIONS,"-o",k+".olean",name)
            check(lines.decode().splitlines()==expected(k),"wrong axiom report for "+k)
            checker = run("leanchecker",k)
            check(not checker,"unexpected checker output for "+k)
            out[k+".log"] = lines
            print("Lean and leanchecker",k,len(expected(k)),flush=True)
    return out


def summary(files, *, current=False):
    result = json.loads(files["security.json"])
    native_data = json.loads(files["native.json"])
    return {
        "arm":pin.ARM["new"][0],"sail":pin.SAIL["0.19"][0],
        "model":existing.MODEL,"observations":existing.REPORT,
        "readers_sha256":current_readers() if current else issued_readers(),
        "files_sha256":{k:digest(v) for k,v in files.items()},
        "lean":"4.30.0","options":list(OPTIONS),"leanchecker":list(MODULES),
        "conclusions":sum(len(expected(k)) for k in MODULES),
        "new_conclusions":sum(len(expected(k)) for k in NEW),
        "operational_controls":len(result["controls"]),
        "schema_controls":len(result["malformed"]),
        "native_cases":native_data["cases"],"native_results":native_data["results"],
    }


def build(args):
    # Historical wrapper rows are taken from the prior pinned packet.
    # Recompute all the current address and register observations.
    packet = pin.read(args.observations,1<<20,existing.REPORT)
    obs = json.loads(packet)
    info,_,sail = pin.arm(args.source,"new")
    srcdir = args.source if args.source.name=="src" else args.source/"src"
    base = sail["src/v8_base.sail"].decode()
    impl = pin.read(srcdir/"impdefs.sail",1<<20,dict(info["inputs"])["src/impdefs.sail"]).decode()
    model = pin.read(args.model,512<<20,existing.MODEL)
    check(obs["new_sha256"] == existing.MODEL,"wrong regenerated C")
    print("Reading generated C and the pinned Sail configuration",flush=True)
    src,code,loc = paths.extract(base,impl,model)
    check(registers.project(base,model,impl,args.library) == obs["registers"],"changed register model")
    check(registers.context.project(base,model) == obs["context"],"changed context")
    check(existing.tokens.emulator_projection(args.library,srcdir,model) == obs["callbacks"],"changed callbacks")
    flow = existing.translation_flow
    address = obs["address"]
    a,b = src[paths.CALLER],code[paths.CALLER]
    rows = flow.observe(a,False)
    check(rows == flow.observe(b,True) and canonical(rows) == canonical(address["current"]) and
          address["current"] == address["output"] and
          flow.controls(a,b,rows) == address["controls"],"wrong current wrappers")
    extra = paths.project(src,code,loc,obs)
    extra.update(controls=exercise(src,code,loc,obs,extra),malformed=malformed(extra))
    print("Checked projection and mutation controls",len(extra["controls"]),len(extra["malformed"]),flush=True)
    differential = execute(model,code,args.library,obs,extra,args.compiler,args.gmp)
    print("Generated C runtime",differential["results"],flush=True)
    srcs = lean_sources(obs,extra)
    logs = cold(srcs,args.lean_bin)
    files = {"observations.json":packet,"security.json":canonical(extra),"native.json":canonical(differential),
             **srcs,**logs}
    return {**files,"manifest.json":canonical(summary(files,current=True))}


def verify(files, *, current=False):
    files = files.copy()
    manifest = files.pop("manifest.json")
    checked = checked_manifest(manifest,current)
    expected_files = checked["files_sha256"]
    check({k:digest(v) for k,v in files.items()}==expected_files,"changed packet file")
    check(digest(files["observations.json"])==existing.REPORT,"changed observations")
    check(summary(files,current=current)==checked,"wrong summary or reader sources")
    obs, result = (json.loads(files[k+".json"]) for k in ("observations","security"))
    check(result["sail"]==result["generated"],"different semantic programs")
    check(malformed(result)==result["malformed"],"bad schema controls")
    src = lean_sources(obs,result)
    for k in MODULES:
        name = k+".lean"
        check(files[name]==src[name],"different Lean proof "+k)
        check(files[k+".log"].decode().splitlines()==expected(k),"wrong conclusion list "+k)
    return checked


def load(folder, *, current=False):
    manifest = pin.read(folder/"manifest.json",1<<18,None if current else MANIFEST)
    checked = checked_manifest(manifest,current)
    files = {"manifest.json":manifest}
    for key, expected_hash in checked["files_sha256"].items():
        files[key] = pin.read(folder/key,1<<20,expected_hash)
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle",type=Path,help="offline verification of a previous output directory")
    for arg in ("source","model","library","observations","lean-bin","gmp","out"):
        p.add_argument("--"+arg,type=Path)
    p.add_argument("--compiler",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--controls",action="store_true",help="reject changes to the offline evidence")
    p.add_argument("--current",action="store_true",help="verify a locally rebuilt packet with the current reader identities")
    args = p.parse_args()
    if args.current and not args.bundle:
        p.error("--current requires --bundle")
    if args.controls and not args.bundle:
        p.error("--controls requires --bundle")
    inputs = (args.source,args.model,args.library,args.observations,args.lean_bin,args.out)
    if args.bundle:
        if any(inputs) or args.gmp:
            p.error("--bundle is an offline operation")
        files = load(args.bundle,current=args.current)
        record = verify(files,current=args.current)
        if args.controls:
            print("Rejected",len(packet_controls(files,current=args.current)),"changes to the evidence.")
    else:
        if not all(inputs) or args.out.exists():
            p.error("supply --source --model --library --observations --lean-bin and a fresh --out")
        files = build(args)
        record = verify(files,current=True)
        args.out.mkdir()
        for key,value in files.items():
            (args.out/key).write_bytes(value)
        verify(load(args.out,current=True),current=True)
    print(digest(files["manifest.json"]),record["conclusions"],"conclusions,",record["native_cases"],"native inputs")


if __name__ == "__main__":
    main()
