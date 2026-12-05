"""Transport the complete SHA-512 proof only after decoding both new linked routines."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN, linkage, signed, words
from macho import Image, require
from norito import sha,write_json
from release.compose_sha_final_domains import source_domains
from release.sha512_final_progress import WIDTHS,observed,ops_for,path


def prepare(image,core,out):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    source_domains(core)
    ids=image.core_entries(core)
    fns={f["name"]["name"]:ids[i] for i,f in enumerate(core["fns"]) if f["name"]["module"]=="sha512"}
    base,body=fns["finalize"]; compressor,rounds=fns["compress"]
    imports,probes=linkage(image)
    raw=words(body)
    imp=[pc for pc,name in imports.items() if name in ("_exit","___stack_chk_fail")]
    env=", ".join("#["+ ",".join(map(str,sorted(xs)))+"]" for xs in ([compressor],imports,imp,probes))
    table_imm=((raw[15]>>5)%2**19)*4+(raw[15]>>29)%4
    table=((base+60)//4096+signed(table_imm,21))*4096+(raw[16]>>10)%4096
    data=list(image.read(table,24))
    require(tuple(int.from_bytes(data[i:i+8],"little") for i in (0,8,16))==WIDTHS[:3],"new width table changed")
    ops=ops_for(image,base,body,compressor)
    tested=0
    for tag in range(4):
        for good in (False,True):
            for residue in range(128 if good else 1):
                pad="last" if residue==127 else "early" if residue<112 else "late"
                trace,_=path(ops,tag,good,pad,True)
                actual,calls=observed(image,imports,base,body,compressor,tag,residue,good)
                require(trace==actual and calls==sum(ops[i]==("compress",) for i in trace),
                        "new full native register/memory path differs")
                tested+=1
    sources=["import Sha512FinalProgress","import Lean","open Norito.Native.Flow Sha512FinalProgress",
             "namespace Sha512FinalRebound","set_option maxRecDepth 65536","set_option maxHeartbeats 0",
             f"def newEnv : Env := ⟨{env}⟩",f"def words : Array Nat := #{raw}",
             f"def compressed : List Nat := {list(words(rounds))}",
             "theorem sameCompressor : Norito.Native.FixedRounds.lift compressed = some CompressorSha512.machine := by decide +kernel",
             f"def projected := (List.range words.size).mapM (liftOne newEnv {base} {compressor} words)",
             "theorem sameControl : projected = some program.toList := by decide +kernel",
             f"theorem widthLiterals : widthAddress {base+60} words[15]! words[16]! = some {table} ∧",
             f"    ([0,8,16].map (fun n => le ((({data} : List Nat).drop n).take 8))) = [48,64,28] := by decide +kernel",
             "theorem typedLoads : words[11]! = 0xf9400434 ∧ words[12]! = 0xb9400008 ∧ words[17]! = 0xf8687928 ∧",
             "    words[22]! = 0x52800408 ∧ words[43]! = 0xf9406676 ∧ words[44]! = 0x92401ad7 := by decide +kernel",
             "theorem preservesLive : preserved words 12 161 20 [] ∧ preserved words 45 56 23 [] ∧",
             "    preserved words 112 161 8 [158] ∧ preserved words 119 146 10 [145] := by decide +kernel",
             "theorem nativeFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :",
             "    let c := classify tag capacity consumed guardSame",
             "    Norito.Native.FixedRounds.lift compressed = some CompressorSha512.machine ∧",
             "    ∃ r, Runs (projected.getD []).toArray c initial r ∧ r.cost ≤ caseLimit c ∧",
             "      r.ending = expectedEnding guardSame ∧ r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) := by",
             "  refine ⟨sameCompressor,?_⟩",
             "  simpa only [sameControl,Option.getD_some,Array.toArray_toList] using (caseFinishes tag capacity consumed guardSame)",
             "open Lean in","run_cmd do","  for a in ← collectAxioms ``nativeFinishes do",
             "    unless #[`propext,`Classical.choice,`Quot.sound].contains a do",
             '      throwError "unexpected axiom {a}"',"#print axioms nativeFinishes","end Sha512FinalRebound"]
    src="\n".join(sources)+"\n"
    file=out/"Sha512FinalRebound.lean";file.write_text(src)
    return dict(image_sha256=sha(image.data),entry="sha512::finalize",pc=base,callee=compressor,
                machine_sha256=sha(body),callee_machine_sha256=sha(rounds),
                compressor_calls=[base+4*i for i,o in enumerate(ops) if o==("compress",)],
                output_loops=[base+0x248,base+0x284],width_table=table,full_sha_interpreter_cases=tested,
                proof_sha256=sha(src.encode()),theorem="Sha512FinalRebound.nativeFinishes")


def proof_dependencies(previous, compressor_dir):
    previous, compressor_dir = (Path(p).resolve() for p in (previous, compressor_dir))
    control = previous / "control"
    old = json.loads((previous / "sha512-final-progress.json").read_bytes())
    rounds = json.loads((compressor_dir / "fixed-rounds.json").read_bytes())
    require(old["image_sha256"] == rounds["image_sha256"], "different archived SHA images")

    def module(directory, name):
        source = (directory / (name + ".lean")).read_bytes()
        obj = (directory / (name + ".olean")).read_bytes()
        return {"source_sha256": sha(source), "olean_sha256": sha(obj)}

    modules = {
        "Sha512FinalProgress": module(previous, "Sha512FinalProgress"),
        "ControlBounds": module(control, "ControlBounds"),
        "Flow": module(control, "Flow"),
        "CompressorSha512": module(compressor_dir, "CompressorSha512"),
        "FixedRounds": module(compressor_dir, "FixedRounds"),
    }
    require(modules["Sha512FinalProgress"]["source_sha256"] == old["proof_sha256"]
            and modules["CompressorSha512"]["source_sha256"] == rounds["entries"]["sha512::compress"]["proof_sha256"]
            and modules["FixedRounds"]["source_sha256"] == rounds["model_sha256"],
            "archived SHA dependencies do not match their proof receipts")
    return {
        "previous_directory": str(previous), "control_directory": str(control),
        "compressor_directory": str(compressor_dir), "image_sha256": old["image_sha256"],
        "compressor_machine_sha256": rounds["entries"]["sha512::compress"]["machine_sha256"],
        "modules": modules,
    }


def finish(out,previous,compressor_dir,report):
    out,previous,compressor_dir=map(lambda p:Path(p).resolve(),(out,previous,compressor_dir))
    old=json.loads((previous/"sha512-final-progress.json").read_bytes())
    require(sha((previous/"Sha512FinalProgress.lean").read_bytes())==old["proof_sha256"],"stale prior SHA proof")
    dependencies = proof_dependencies(previous, compressor_dir)
    src=out/"Sha512FinalRebound.lean"
    require(sha(src.read_bytes())==report["proof_sha256"],"changed rebind source")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(out,previous,previous/"control",compressor_dir))))
    job=subprocess.run(["lean","-DwarningAsError=true","-R",out,"-o",src.with_suffix(".olean"),src],
                       cwd=PIN,env=env,text=True,capture_output=True)
    if job.returncode:
        raise ValueError(job.stdout+job.stderr)
    (out/"axiom-audit.log").write_text(job.stdout+job.stderr)
    subprocess.run(["leanchecker","Sha512FinalRebound"],cwd=PIN,env=env,check=True)
    report.update({k:old[k] for k in ("complete_instruction_bound","one_block_maximum","bad_capacity_maximum",
                                       "callee_instructions","maximum_caller_words","domain","widths")})
    report["source_progress_proof"]=old["proof_sha256"]
    require(proof_dependencies(previous, compressor_dir) == dependencies, "SHA dependencies changed during replay")
    report["dependencies"] = dependencies
    report["olean_sha256"] = sha(src.with_suffix(".olean").read_bytes())
    write_json(out/"sha512-final-progress.json",report)
    return report


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("image","core","out","previous","compressor_dir"):
        p.add_argument(n,type=Path)
    a=p.parse_args()
    print(finish(a.out,a.previous,a.compressor_dir,prepare(Image(a.image),json.loads(a.core.read_bytes()),a.out)))
