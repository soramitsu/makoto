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
    from . import regenerated_replay as replay, regenerated_projection as existing
    from . import security_paths as paths, security_tests as tests, security_native as native
else:
    import regenerated_replay as replay
    import regenerated_projection as existing
    import security_paths as paths
    import security_tests as tests
    import security_native as native

HERE = Path(__file__).resolve().parent
registers = paths.registers
pin = registers.census.pin
check, digest, canonical = replay.check, replay.digest, replay.canonical
MANIFEST = "ba8dd0cd3b4af262335a43e43a45af84afd43dd1cc3c78ddafdd8178bde42544"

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
READERS = ("security_paths","security_tests","security_native","security_replay","sail_preflight",
           "regenerated_census","regenerated_projection","regenerated_replay","decode_syntax",
           "translation_flow","translation_registers","register_modes","register_runtime",
           "emulator_callbacks","translation_context")
OPTIONS = ("-j1","-s262144","-DautoImplicit=false","-DwarningAsError=true")


def readers():
    result = {}
    for key in READERS:
        data = pin.read(HERE/(key+".py"),1<<20)
        if key == "security_replay":
            # The expected digest of this manifest is the sole excluded field.
            pattern = rb'^MANIFEST = "[a-f0-9]{64}"$'
            data,n = re.subn(pattern,b'MANIFEST = "<digest>"',data,flags=re.M)
            check(n==1,"missing manifest pin")
        result[key] = digest(data)
    return result


def lean_sources(obs, record):
    src = {k:pin.read(HERE/(k+".lean"),1<<20) for k in MODULES if k not in GENERATED}
    src.update({
        "AddressInstances":replay.translation_flow.witness(obs["address"]).encode(),
        "EmulatorReadback":replay.emulator_callbacks.witness(obs["callbacks"]).encode(),
        "ContextTables":registers.context.witness(obs["context"]).encode(),
        "RegisterTables":registers.witness(obs["registers"],obs["context"]).encode(),
        "SecurityTables":paths.witness(record).encode(),
    })
    return {k+".lean":src[k] for k in MODULES}


def expected(key):
    names,levels = NEW[key] if key in NEW else replay.EXTRA[key]
    ns = "ArmSecurity" if key in NEW else key
    return [replay.conclusion(ns,k,l) for k,l in zip(names.split(),levels,strict=True)]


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


def summary(files):
    result = json.loads(files["security.json"])
    native_data = json.loads(files["native.json"])
    return {
        "arm":pin.ARM["new"][0],"sail":pin.SAIL["0.19"][0],
        "model":existing.MODEL,"observations":existing.REPORT,
        "readers_sha256":readers(),"files_sha256":{k:digest(v) for k,v in files.items()},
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
    check(replay.emulator_callbacks.project(args.library,srcdir,model) == obs["callbacks"],"changed callbacks")
    flow = replay.translation_flow
    address = obs["address"]
    a,b = src[paths.CALLER],code[paths.CALLER]
    rows = flow.observe(a,False)
    check(rows == flow.observe(b,True) and canonical(rows) == canonical(address["current"]) and
          address["current"] == address["output"] and
          flow.controls(a,b,rows) == address["controls"],"wrong current wrappers")
    extra = paths.project(src,code,loc,obs)
    extra.update(controls=tests.exercise(src,code,loc,obs,extra),malformed=tests.malformed(extra))
    print("Checked projection and mutation controls",len(extra["controls"]),len(extra["malformed"]),flush=True)
    differential = native.execute(model,code,args.library,obs,extra,args.compiler,args.gmp)
    print("Generated C runtime",differential["results"],flush=True)
    srcs = lean_sources(obs,extra)
    logs = cold(srcs,args.lean_bin)
    files = {"observations.json":packet,"security.json":canonical(extra),"native.json":canonical(differential),
             **srcs,**logs}
    return {**files,"manifest.json":canonical(summary(files))}


def verify(files):
    files = files.copy()
    manifest = files.pop("manifest.json")
    check(digest(manifest)==MANIFEST,"changed security manifest "+digest(manifest))
    expected_files = json.loads(manifest)["files_sha256"]
    check({k:digest(v) for k,v in files.items()}==expected_files,"changed packet file")
    check(digest(files["observations.json"])==existing.REPORT,"changed observations")
    check(summary(files)==json.loads(manifest),"wrong summary or reader sources")
    obs, result = (json.loads(files[k+".json"]) for k in ("observations","security"))
    check(result["sail"]==result["generated"],"different semantic programs")
    check(tests.malformed(result)==result["malformed"],"bad schema controls")
    src = lean_sources(obs,result)
    for k in MODULES:
        name = k+".lean"
        check(files[name]==src[name],"different Lean proof "+k)
        check(files[k+".log"].decode().splitlines()==expected(k),"wrong conclusion list "+k)
    return json.loads(manifest)


def load(folder):
    manifest = pin.read(folder/"manifest.json",1<<18,MANIFEST)
    files = {"manifest.json":manifest}
    for key, expected_hash in json.loads(manifest)["files_sha256"].items():
        files[key] = pin.read(folder/key,1<<20,expected_hash)
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle",type=Path,help="offline verification of a previous output directory")
    for arg in ("source","model","library","observations","lean-bin","gmp","out"):
        p.add_argument("--"+arg,type=Path)
    p.add_argument("--compiler",type=Path,default=Path("/usr/bin/clang"))
    args = p.parse_args()
    inputs = (args.source,args.model,args.library,args.observations,args.lean_bin,args.out)
    if args.bundle:
        if any(inputs) or args.gmp:
            p.error("--bundle is an offline operation")
        record = verify(load(args.bundle))
    else:
        if not all(inputs) or args.out.exists():
            p.error("supply --source --model --library --observations --lean-bin and a fresh --out")
        files = build(args)
        record = verify(files)
        args.out.mkdir()
        for key,value in files.items():
            (args.out/key).write_bytes(value)
        verify(load(args.out))
    print(MANIFEST,record["conclusions"],"conclusions,",record["native_cases"],"native inputs")


if __name__ == "__main__":
    main()
