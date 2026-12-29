"""Run or authenticate reset-to-MOPS trials for both combined Armv9.4-A builds."""
import argparse
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor
import json
import struct
import subprocess
from threading import get_ident
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_mops
import integrated_build as build
import integrated_memory_binding as binding
import thumb_reset
import integrated_memory_extract as extract
import integrated_memory_resume as resume
import integrated_policy as policy
import operand_proofs as proof
from execution_dimensions import check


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


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","effects","build","policy-build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm","effects"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    check(all(bool(v)==bool(a.out) for v in (a.lean_bin,a.gmp,a.build,a.policy_build)),
          "use --build --policy-build --gmp and --lean-bin with --out")
    model,lib,_ = build.inputs(a.packet,a.arm)
    sites,_ = policy.source(a.packet)
    rules = policy.select(sites)
    changed,_ = policy.apply(model,rules)
    check(proof.digest(changed)==policy.MODEL and
          rules["Unpredictable_MOPSOVERLAP31"]=="Constraint_UNDEF","wrong MOPS policy")
    selectors,tables = binding.checked(a,model)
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
    files["IntegratedMemoryExtracted"] = extract.lean(tables["effects"])
    files["IntegratedMemoryObserved"] = observations(samples)
    files["IntegratedMemoryResume"] = (proof.HERE/"IntegratedMemoryResume.lean").read_text()
    files["IntegratedMemoryGate"] = resume.lean(tables["resume"])
    imports = "import IntegratedMemoryObserved\nimport IntegratedMemoryGate\nopen NiuePay.IntegratedMemory"
    proof.seal(a,REPORT,files,tables,report,imports,FALSE,blobs)


if __name__=="__main__":
    main()
