"""Compose all ordered decoder rows with the integrated entry and return semantics."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import dispatch_c
import dispatch_checks
import dispatch_proof
import dispatch_source
from open_operands import dims
import integrated_policy
import operand_proofs as proof
import terminal_calls

check,read,digest = terminal_calls.check,terminal_calls.read,terminal_calls.digest
HERE = Path(__file__).resolve().parent
REPORT = "eb8a3f07e1e32502d317c45af0c3967af8415f882f1f3c281e08974ad8e953ec"

def generate(files, groups):
    dec = re.findall(r'⟨"(zdecode_\w+)","zexecute_',files["InnerJoinRows"])
    terminal = re.findall(r'if fn = "(zdecode_\w+)" then some',files["TerminalProgram"])
    it = sorted(re.findall(r'"(zdecode_\w+)".*?,\.it,',"\n".join(
        files["Inner"+k+"Rows"] for k in ("Guarded","Reply","Builtin"))))
    check((len(dec),len(terminal),len(it),len(set(it)))==(3909,30,24,24),"wrong decoder split")
    rows = [r.target for rs in groups.values() for r in rs]
    check(len(set(rows))==3939 and sorted(rows)==sorted(dec+terminal),"incomplete join")
    index = {name:divmod(i,64) for i,name in enumerate(dec)}
    index.update({name:(62,i) for i,name in enumerate(terminal)})
    start = ["namespace NiuePay.SemanticsDecode","open Dispatch","set_option autoImplicit false",
             "set_option maxHeartbeats 32000000","set_option maxRecDepth 65536","noncomputable section"]
    end = ["end","end NiuePay.SemanticsDecode",""]
    a = ["import Dispatch","import InnerChain",*start,
         "def blocks : List (List InnerJoin.Decoder) := ["+
             ",".join("InnerJoin.p"+str(i) for i in range(0,3909,64))+"]",
         "def itNames : List String := "+json.dumps(it),
         "def leaves : List String := "+json.dumps(terminal),
         "theorem blocks_eq : blocks.flatten = InnerJoin.inventory := rfl",
         "#print axioms blocks_eq",*end]
    chunks = {f"SemanticsDecodeChunk{i}":["import DispatchProgram","import SemanticsDecodeIndex",*start]
              for i in range(12)}
    b = [*(f"import {k}" for k in chunks),*start,
         "theorem combine {t : Bool} {a b : List Row} (x : Covers t a) (y : Covers t b) :",
         "    Covers t (a ++ b) := fun r h => (List.mem_append.mp h).elim (x r) (y r)",
         "#print axioms combine"]
    count = 0
    for group,rs in groups.items():
        thumb = str(group=="T16").lower()
        result = ""
        for offset in range(0,max(1,len(rs)),128):
            part = f"{group}Part{offset//128}"
            refs = ",".join("(%d,%d)"%index[r.target] for r in rs[offset:offset+128])
            chunks[f"SemanticsDecodeChunk{count%12}"].extend([
                f"theorem cover{part} : Covers {thumb} source{part} :=",
                f"  covered _ _ [{refs}] (by decide +kernel)",f"#print axioms cover{part}"])
            count += 1
            result = f"combine ({result}) cover{part}" if result else "cover"+part
        b.extend([f"theorem cover{group} : Covers {thumb} source{group} := {result}",
                  f"#print axioms cover{group}"])
    b.extend(["theorem groups (g : String) (word : Nat) (before after : Int) (fn : String) (xs : List Nat)",
              "    (hit : sourceGroup g word before = (after,.call fn xs)) :",
              "    Selected (decide (g = \"T16\")) word before after fn xs := by",
              "  unfold sourceGroup at hit"])
    for group in groups:
        b.extend([f'  by_cases h : g = "{group}"', "  · rw [if_pos h] at hit",
                  "    subst g",f"    exact traced cover{group} hit","  rw [if_neg h] at hit","  clear h"])
    b.extend(["  simp at hit","#print axioms groups",*end])
    return {k:"\n".join(v+end) for k,v in chunks.items()} | {"SemanticsDecodeNames":"\n".join(a),"SemanticsDecodeTables":"\n".join(b)}


IMPORTS = """import SemanticsDecodeStep
open NiuePay NiuePay.SemanticsDecode
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000"""

FALSE = [
    'high (11,5,29) = true',
    'high (6,10,928) = true',
    'Fits "T16" 65536',
    'Fits "A64" 4294967296',
    'errorCode "See" = 1',
    'errorCode "ExceptionTaken" = 0',
    'errorCode "Undefined" = errorCode "Unpredictable"',
    'Dispatch.eligible false 0 7 ⟨7,[],[],false,[],"",[],""⟩ = true',
    'check false (Dispatch.sourceA64_SVEPart0.head (by decide)) (4,2) = true',
    'check false (Dispatch.sourceA64_ReservedPart0.head (by decide)) (62,28) = true',
    'itNames.contains "zdecode_aarch32_instrs_ADC_r_T1enc_A_txt" = false',
]

def inputs(packet, arm, integrated):
    files,old,doc = terminal_calls.inputs(packet,arm)
    folder = arm/"compiler/terminal"
    report = json.loads(read(folder/"report.json",1<<20,terminal_calls.PIN))
    terminal_calls.validate(report["results"])
    check(dict(**doc,results=report["results"]) == report and
          read(folder/"TerminalProgram.lean",1<<20) == files["TerminalProgram"].encode(),
          "different terminal packet")
    old.update(report["results"])
    record,inner = dims.pinned(integrated/"lookup",proof.STAGES["policy"]["report"])
    shared = {k[:-5]:v.decode() for k,v in inner.items() if k.endswith(".lean")}
    check(len(shared)==92 and files.keys().isdisjoint(shared),"different inner modules")
    check(proof.validate(shared,record["logs"])==record["audited"],"inner logs")
    files.update(shared)
    old.update(record["logs"])
    check(len(files)==230 and files.keys()==old.keys(),"different base proof closure")
    model,_,_,rules = integrated_policy.inputs(packet,arm)
    src = dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    gen = dispatch_c.read(model)
    stats = dispatch_checks.compare(src,gen)
    fresh = dispatch_proof.modules(src,gen)
    fresh["DispatchClassification"] = dispatch_proof.classification(src[0])
    for k in ("SailFields","Dispatch","DispatchExceptions"):
        fresh[k] = (HERE/(k+".lean")).read_text()
    check(len(fresh)==70 and all(files[k]==v for k,v in fresh.items()),"changed dispatch model")
    new = generate(files,src[0])
    for suffix in ("Index","Route","Body","Step","All"):
        name = "SemanticsDecode"+suffix
        new[name] = (HERE/(name+".lean")).read_text()
    check(len(new)==19,"wrong composed proof count")
    summary = dict(terminal=terminal_calls.PIN,integrated=proof.STAGES["policy"]["report"],
        policy_model=integrated_policy.MODEL,policy_replies=rules,groups=stats["groups"],
        clauses=3939,terminals=30,inner=3909,it_preconditions=24,calls=11235,targets=2573,
        raw_dispatch_modules=len(fresh),parents={k:digest(v.encode()) for k,v in files.items()})
    return files,old,new,summary

def result(new,summary,logs):
    data = {k+".lean":v.encode() for k,v in new.items()}
    summary = dict(summary,logs=logs,audited=proof.validate(new,logs),negative=FALSE,
                   files={k:digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(summary)
    return data

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","integrated"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    p.add_argument("--lean-bin",type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    parents,expected,new,summary = inputs(a.packet,a.arm,a.integrated)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve()/"proof",a.lean_bin.resolve()
            all_logs = audit.replay(parents|new,root,lean,a.jobs)
            check({k:all_logs[k] for k in parents}==expected,"different parent logs")
            proof.reject(root,lean,IMPORTS,FALSE)
            logs = {k:all_logs[k] for k in new}
    data = result(new,summary,logs)
    check(digest(data["report.json"])==REPORT,"changed proof report")
    if a.archive:
        check({p.name for p in a.archive.iterdir()}==data.keys(),"wrong archive inventory")
        for k,v in data.items():
            check(read(a.archive/k,1<<20)==v,"changed "+k)
        print("Authenticated 249 modules and the all-path dispatch report. No Lean execution.")
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
        print("Replayed 249 modules and",len(FALSE),"negative controls.")

if __name__ == "__main__":
    main()
