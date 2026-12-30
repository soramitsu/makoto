"""Run or authenticate reset-to-MOPS or LDPOVERLAP trials for Armv9.4-A."""
import argparse
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import json
import struct
import subprocess
from threading import get_ident
from pathlib import Path
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import effect_mops
import integrated_build as build
import thumb_reset
import integrated_policy as policy
import operand_proofs as proof
from operand_proofs import abi, check, read


REPORT = "23637ded2f86bdb23a3cade1365de324b950d738642f2a5a87c4e801d193bb21"
EXECUTABLES = {
    "combined":{"clean":"280e8aa55581dee23aa0360ee0508a25a0f133616b76284b68295b9ecd821350",
                "monitored":"ddb3f92f03cd91dbfaa65a17161988c5d137c6c665281c25c83232721c45f6f1"},
    "policy":{"clean":"2dd3260151e7773b67d816b192706f6fcf621ed0783cceb9affc80da70998681",
              "monitored":"4d14853ac6d3647361af5b79e97460b81b4264ca5ba01c96fe33e296d233cbc1"}}
FALSE = [
    "generated ⟨.cpy,true,4096,4097,5⟩ = some ⟨4096,4097,5,0⟩",
    "generated ⟨.cpy,false,4096,8192,5⟩ = some ⟨4101,8197,5,2⟩",
    "generated ⟨.cpyf,true,4096,8192,5⟩ = some ⟨4101,8197,5,0⟩",
    "generated ⟨.set,true,4096,255,7⟩ = some ⟨4103,262,-7,0⟩",
    "generated ⟨.setg,true,4097,0,16⟩ = some ⟨4113,0,-16,0⟩",
    "generated ⟨.setg,false,4096,0,15⟩ = some ⟨4096,0,15,2⟩",
    "generated ⟨.setg,true,4097,0,0⟩ = none",
    "generated ⟨.setg,false,4096,0,0x8000000000000000⟩ = some ⟨4096,0,0x7fffffffffffffff,2⟩",
    "resume .cpy true false ⟨4096,0,1,2⟩ = .start 1",
    "resume .cpyf false true ⟨4096,0,1,0⟩ = .mismatch false true",
    "resume .set true true ⟨4096,0,0,2⟩ = .mismatch true true",
    "resume .setg true false ⟨4097,0,16,0⟩ = .start 16",
    "resume .setg false false ⟨4096,0,15,2⟩ = .start 15",
    "resume .setg false true ⟨4097,0,15,2⟩ = .alignment"]


OBSERVER = proof.HERE / "mops_observer"
DISPATCH = "reconciliation/mops_dispatch"
SETUP = "reconciliation/mops_setup"


def sail_function(text,name):
    return proof.run_checker(DISPATCH,["function",name],[text.encode()]).decode()


def expressions(kind,src,body):
    prologue,continuation = json.loads(proof.run_checker(SETUP,["source",kind],[src]))
    effect = json.loads(proof.run_checker(SETUP,["extract",kind],[body]))
    gate = json.loads(proof.run_checker(SETUP,["evaluate",kind],[body]))
    return effect | {"source":prologue}, gate | {"source":continuation}


def equations(tables):
    files = {}
    for name,mode,key in (("IntegratedMemoryExtracted","setup-lean","effects"),
                          ("IntegratedMemoryGate","gate-lean","resume")):
        template = (proof.HERE/"mops_setup"/(name+".lean.in")).read_bytes()
        files[name] = proof.run_checker(SETUP,[mode],[proof.serialized(tables[key]),template]).decode()
    return files


def memory_tables(a,model):
    _,tables = proof.pinned(a.effects/"mops",effect_mops.REPORT)
    root = a.packet/"inputs/new/arm-v9.4-a"
    inputs = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    sail,mem,stubs = (read(root/name,12<<20,inputs[name]) for name in
                      ("src/instrs64.sail","src/mem.sail","src/stubs.sail"))
    groups,misses,roots = audit.read_source(root)
    spans = abi.census.index(model)
    def reader(entry):
        return audit.dispatch_unit(entry,model[spans["z__Decode"+entry]])
    group = "A64_LoadStore"
    raw,miss = reader(group)
    rows = groups[group]
    check(miss==misses[group] and rows==audit.converted(raw),"different LoadStore route")
    raw,miss = reader("A64")
    routes = audit.converted_routes(raw)
    check(miss is None and routes==[*roots["A64"][:-1],([],roots["A64"][-1][1])],"A64 root")

    # Send authenticated definitions to the two independent readers in
    # their original order. Each input retains its unmodified whitespace.
    def bodies(names):
        return proof.serialized({key:model[spans[key]].decode() for key in names})
    records = proof.serialized([asdict(row) for row in rows])
    decoders = bodies(row.target for row in rows if "mcpymset" in row.target)
    labels,selectors = json.loads(proof.run_checker(DISPATCH,["labels"],
                                  [sail,records,tables["sites.json"],decoders]))
    requests = proof.serialized(selectors)
    opcodes = proof.run_checker("reconciliation/mops_trials",["opcodes"],[requests])
    words = json.loads(proof.run_checker(DISPATCH,["paths"],
                       [proof.serialized(routes),records,requests,opcodes]))
    names = json.loads(proof.run_checker(DISPATCH,["names"],[]))
    choices = json.loads(proof.run_checker(DISPATCH,["choices"],[mem,stubs,bodies(names),model]))

    effects,gates = [],[]
    for kind,target in zip(("cpy","cpyf","set","setg"),effect_mops.TARGETS,strict=True):
        src = proof.run_checker(DISPATCH,["function",target],[sail])
        row,gate = expressions(kind,src,model[spans[target]])
        effects.append(row)
        gates.append(gate)
    return selectors,dict(sites=labels,words=words,effects=effects,resume=gates,choices=choices)


def source(model,template="driver.c.in"):
    return proof.run_checker("reconciliation/mops_observer", ["driver"],
                             [(OBSERVER/template).read_bytes(), thumb_reset.abi(model).encode(), model])


def instrument(rts):
    return proof.run_checker("reconciliation/mops_observer", ["instrument"],
                             [(OBSERVER/"access.c.in").read_bytes(), rts])


def link(folder,gmp,driver,obj,files,observer,*,policy=False):
    # Link the unaltered runtime first, then use precisely the same inputs
    # and command with the checked replacement of rts.c.
    build.link(folder,gmp,driver,obj,files,policy=policy).rename(folder/"clean")
    check(observer==instrument(files["rts.c"]),"observer drift")
    (folder/"rts.c").write_bytes(observer)
    build.link_trial(folder,gmp,(),"monitored")
    return {name:proof.digest((folder/name).read_bytes()) for name in ("clean","monitored")}


def run(folder,raw):
    dest = folder/f"events-{get_ident()}"
    def call(name,*args):
        proc = subprocess.run([folder/name,*args],input=raw,cwd=folder,capture_output=True,timeout=5)
        check(not proc.returncode and not proc.stderr,
              f"{name} {proc.returncode} {proc.stderr[:160]!r}")
        return proc.stdout
    observed = call("monitored",dest)
    clean = call("clean")
    check(clean==observed,"different architectural observations")
    events = dest.read_bytes()
    dest.unlink()
    return clean,events


def observations(samples):
    out = ["import IntegratedMemoryExtracted","namespace NiuePay.IntegratedMemory",
           "set_option autoImplicit false","set_option maxHeartbeats 2000000",
           "def observed (i : Input) (o : Option Writeback) := decide (generated i = o)"]
    for index in range(0,len(samples),16):
        name = f"batch{index//16}"
        tests = samples[index:index+16]
        out += [f"theorem {name} :",
                "    ("+" &&\n     ".join(tests)+") = true := by decide +kernel",
                "#print axioms "+name]
    out += ["end NiuePay.IntegratedMemory",""]
    return "\n".join(out)


Trial = namedtuple("Trial", "kind option config tag registers dst count src flags stages label width")


def compare(row,expected,observed):
    for name,size,a,b in zip(("state","access"),(650,32),expected,observed,strict=True):
        if a == b:
            continue
        diff = proof.run_checker("reconciliation/mops_trials", ["difference"], [a,b])
        pos,left,right = json.loads(diff)
        trial = Trial(*(row[k] for k in Trial._fields))
        raise ValueError(f"{name} {trial} record {pos//size} offset {pos%size} expected {left} got {right}")


def collect(selectors,words,folders,schedule=map):
    packet = proof.run_checker("reconciliation/mops_trials", ["generate"],
                               [proof.serialized(selectors), proof.serialized(words)])
    # Three byte lengths, the binary streams, and one metadata object.
    blobs = {}
    offset = 24
    for key,size in zip(("inputs.bin","states.bin","events.bin"),
                        struct.unpack_from("<3Q",packet),strict=True):
        blobs[key] = packet[offset:offset+size]
        offset += size
    meta = json.loads(packet[offset:])
    records = meta["trials"]
    for row in records:
        row["registers"] = tuple(row["registers"])
        row["stages"] = tuple(row["stages"])
        row["offsets"] = {k:tuple(row["offsets"][k]) for k in blobs}
    counts = {k:Counter(v) for k,v in meta["counts"].items()}

    def replay(row):
        parts = []
        for key,data in blobs.items():
            start,size = row["offsets"][key]
            parts.append(data[start:start+size])
        raw,*expected = parts
        for name,folder in folders.items():
            if row["suite"] == "common" or name == "policy":
                compare(row,expected,run(folder,raw))

    if folders:
        for _ in schedule(replay,records):
            pass
    return blobs,records,counts,meta["samples"]


def execute(args,model,lib,changed,selectors,words,driver_c,observer):
    if args.archive:
        return collect(selectors,words,{})
    fresh,files,obj = build.load(args.build)
    check(fresh==model and files==lib,"combined input drift")
    policy_obj = policy.verify_folder(args.policy_build,changed,lib)
    with TemporaryDirectory() as tmp:
        folders = {name:Path(tmp).resolve()/name for name in EXECUTABLES}
        for name,folder in folders.items():
            folder.mkdir()
            second = name=="policy"
            ids = link(folder,args.gmp,driver_c,policy_obj if second else obj,lib,observer,
                       policy=second)
            check(ids==EXECUTABLES[name],"different native link "+str(ids))
        with ThreadPoolExecutor(max_workers=3) as pool:
            return collect(selectors,words,folders,pool.map)


CHOICES = proof.HERE / "overlap_choices"
CHOICE_REPORT = "d9e4cc7710458a4a01323e5ce18d3c7640778ca3929d1b90116b6e4a9a48f942"
CHOICE_MODEL = "566860e25a082a63d504ff05e12d2dddb3932f2d53c0bb547ec4f671885e94ad"
CHOICE_OBJECT = "8eb94902248ae54297cfbf5497856157cba8217d4046c59dd3eb72fa7fd80937"


def choice_samples():
    return json.loads(audit.invoke("overlap_choices",["samples"]))


def choice_inputs(packet,arm,integrated):
    from decode_bodies import closure
    model,runtime,_,rules = policy.inputs(packet,arm)
    patch,variant = audit.invoke("overlap_choices",["edit"],rules,model).split(b"\n",1)
    check(proof.digest(variant)==CHOICE_MODEL,"policy edit drift")
    _,rows = proof.pinned(integrated/"constraints",policy.CONSTRAINT_REPORT)
    _,inner = proof.pinned(integrated/"lookup",proof.STAGES["policy"]["report"])
    raw = audit.read_source(packet/"inputs/new/arm-v9.4-a")
    gen = audit.read_generated(model)
    audit.paired("compare",raw,gen)
    check(gen==audit.read_generated(variant),"unexpected dispatch edit")
    requests = [json.loads(rows[k+".json"]) for k in ("keys","values","guards")]
    requests.append(raw[0]["A64_LoadStore"])
    uses = json.loads(audit.invoke("overlap_choices",["bind"],requests,
                      inner["InnerJoinRows.lean"],inner["PathRows.lean"]))
    parents = {k[:-5]:v.decode() for data in (rows,inner)
               for k,v in data.items() if k.endswith(".lean")}
    parents.update(audit.paired("modules",raw,gen))
    for k in ("Dispatch","SailFields","SemanticsChoices"):
        parents[k] = (proof.HERE/(k+".lean")).read_text()
    files = closure(parents,"SemanticsChoices")
    check(len(files)==80,"proof closure changed")
    driver = source(model,"choices.c.in")
    check(driver==source(variant,"choices.c.in"),"driver ABI differs")
    artifacts = {"choices.patch":json.loads(patch).encode(),"trial.c":driver,
                 "observations.json":proof.serialized(choice_samples()),
                 "SemanticsChoices.lean":files["SemanticsChoices"].encode()}
    plan = json.loads(read(CHOICES/"claims.json",1<<20))
    report = dict(key="Unpredictable_LDPOVERLAP",uses=uses,policy=policy.MODEL,alternate=CHOICE_MODEL,
                  policy_object=policy.OBJECT,alternate_object=CHOICE_OBJECT,
                  runtime=build.RUNTIME,inner=proof.STAGES["policy"]["report"],constraints=policy.CONSTRAINT_REPORT,
                  modules={k:proof.digest(v.encode()) for k,v in files.items()},negative=plan["controls"])
    return files,artifacts,report,model,variant,runtime


def choice_native(folder,gmp,driver,obj,runtime,expected):
    trials = json.loads(audit.invoke("overlap_choices",["trials"],expected))
    folder.mkdir()
    for name,data in runtime.items():
        (folder/name).write_bytes(data)
    (folder/"trial.c").write_bytes(driver)
    (folder/"armv9.o").write_bytes(obj)
    exe = build.link_trial(folder,gmp,(),"trial")
    for word,pair in trials.items():
        cp = subprocess.run([exe,word],cwd=folder,capture_output=True,check=True,timeout=30)
        check(not cp.stderr and cp.stdout==pair.encode(),
              f"unexpected post-state {word}: {cp.stdout!r} {cp.stderr!r}")
    return proof.digest(exe.read_bytes())


def choice_trials(root,build_path,gmp,model,variant,runtime,driver,cases):
    parent_obj = policy.verify_folder(build_path,model,runtime)
    alt = root/"variant"
    alt.mkdir()
    (alt/"armv9.c").write_bytes(variant)
    for name,data in runtime.items():
        if name.endswith(".h"):
            (alt/name).write_bytes(data)
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0",
                    "-w","-Dmain=armv9main","-c","armv9.c"],cwd=alt,check=True)
    other_obj = read(alt/"armv9.o",128<<20,CHOICE_OBJECT)
    return {k:choice_native(root/k,gmp,driver,obj,runtime,cases[k]) for k,obj in
            [("policy",parent_obj),("alternate",other_obj)]}


def run_choices(a):
    check(not a.build and all(bool(v)==bool(a.out) for v in (a.lean_bin,a.policy_build,a.gmp)),
          "use --policy-build, --gmp and --lean-bin only for a fresh run")
    files,artifacts,report,model,variant,runtime = choice_inputs(a.packet,a.arm,a.choices)
    if a.archive:
        receipt = json.loads(read(a.archive/"report.json",1<<20,CHOICE_REPORT))
        logs,executables = receipt["logs"],receipt["executables"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve(),a.lean_bin.resolve()
            logs = audit.replay(files,root/"proof",lean,a.jobs or 3)
            plan = json.loads(read(CHOICES/"claims.json",1<<20))
            proof.reject(root/"proof",lean,plan["imports"],report["negative"])
            executables = choice_trials(root,a.policy_build,a.gmp.resolve(),model,variant,runtime,
                                        artifacts["trial.c"],json.loads(artifacts["observations.json"]))
    record = dict(report,audited=proof.validate(files,logs),logs=logs,executables=executables,
                  artifacts={k:proof.digest(v) for k,v in artifacts.items()})
    proof.publish(a,CHOICE_REPORT,artifacts | {"report.json":proof.serialized(record)})
    if a.archive:
        print("Authenticated policy choice proof and 10 reset trials. No Lean or native execution.")
    else:
        print("Replayed 80 modules, 9 controls and 10 reset trials.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","build","policy-build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm"))
    kind = p.add_mutually_exclusive_group(required=True)
    kind.add_argument("--effects",type=Path,help="effect packet for reset-to-MOPS trials")
    kind.add_argument("--choices",type=Path,help="integrated packet for LDPOVERLAP trials")
    p.add_argument("--jobs",type=int,choices=range(1,6))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    if a.choices:
        return run_choices(a)
    check(a.jobs is None,"use --jobs only with --choices")
    check(all(bool(v)==bool(a.out) for v in (a.lean_bin,a.gmp,a.build,a.policy_build)),
          "use --build --policy-build --gmp and --lean-bin with --out")
    model,lib,_ = build.inputs(a.packet,a.arm)
    sites,_ = policy.source(a.packet)
    rules = policy.select(sites)
    changed,_ = policy.apply(model,rules)
    check(proof.digest(changed)==policy.MODEL and
          rules["Unpredictable_MOPSOVERLAP31"]=="Constraint_UNDEF","wrong MOPS policy")
    selectors,tables = memory_tables(a,model)
    c = source(model)
    check(c==source(changed),"different observation ABI")
    observer = instrument(lib["rts.c"])
    blobs,cases,counts,samples = execute(a,model,lib,changed,selectors,tables["words"],c,observer)
    blobs.update({"driver.c":c,"observer.c":observer})
    tables["trials"] = cases
    report = dict(combined=build.REPORT,policy=policy.REPORT,previous=effect_mops.REPORT,
                  objects=[build.OBJECT,policy.OBJECT],links=EXECUTABLES,counts=counts,
                  samples=len(samples),opcodes=len(tables["words"]),calls=len(selectors),
                  positions=5*len(selectors))
    print("Memory",counts,"distinct setup outcomes",len(samples),flush=True)
    files = {n:(proof.HERE/(n+".lean")).read_text() for n in ("IntegratedMemory","IntegratedMemorySetup")}
    generated = equations(tables)
    files["IntegratedMemoryExtracted"] = generated["IntegratedMemoryExtracted"]
    files["IntegratedMemoryObserved"] = observations(samples)
    files["IntegratedMemoryResume"] = (proof.HERE/"IntegratedMemoryResume.lean").read_text()
    files["IntegratedMemoryGate"] = generated["IntegratedMemoryGate"]
    imports = "import IntegratedMemoryObserved\nimport IntegratedMemoryGate\nopen NiuePay.IntegratedMemory"
    proof.seal(a,REPORT,files,tables,report,imports,FALSE,blobs)


if __name__=="__main__":
    main()
