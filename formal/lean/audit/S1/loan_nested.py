"""Validate a release with nested control and derive the typed action obligations."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_counter as counter
import loan_control as control

HERE,check,digest = counter.HERE,counter.require,counter.digest
machine = control.loop.machine
FIXTURE = "LoanNested.mkt"
ARCHIVE = "421c5523f28b3ac69f003095ab358de861505419e2c2514e85917ba108e26f16"
TRACE = "33713d3f431301369081c3623f915306b95aaa9e218c925b7e654e4622094325"
MUTATIONS = [(a,b,k.replace("count#s4.","count#s5.")) for a,b,k in counter.MUTATIONS]
NAMES = ["LoanControl"+n for n in ("Effects","VC","Layout","Derive","Reject","Nested","NestedVC")]
VM = "LoanControlNestedVM.lean"
PIN = "b6a11632ee3ed4e5265ea9faa70cdb05a659b93765b67b688f2308a2956cacee"


def validate(folder):
    return counter.validate(folder,fixture=FIXTURE,archive=ARCHIVE,total=27)


def trace(data):
    return counter.check_trace(data, trace=TRACE,
                               counts=lambda n:(88,10) if n == 0 else (47+96*n,6+13*n))


def source(folder):
    validate(folder)
    raw=(folder/"core.json").read_bytes()
    return f"""import LoanControlLayout
import LoanControlDerive

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested
open NativeProof Windows
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def tree : CoreJson.J := {machine.scalar.base.production.tree(json.loads(raw))}
def program : Schema.Program := (Schema.decode tree).getD ⟨"",[],[],[],[],[],[],[],none⟩

theorem encoded : CoreBytes.encode 256 tree = some bytes := by decide +kernel
theorem decoded : Schema.decode tree = some program := by core_refl
theorem projection : CoreBytes.Projected bytes Schema.decode program := ⟨256,tree,encoded,decoded⟩

theorem linked_services : Interface program := ⟨by core_refl,by core_refl⟩

theorem different : sites program = none := by core_refl

def fields : Layout := ⟨locals.slots ++ [.Bool,.Bool],.Int .U16⟩
theorem declared : layout program 9 = some fields := by core_refl

def inner : Code :=
  .loop [.positive 7 0] 7
    (.seq (.run [.positive 8 2])
      (.seq (.branch 8
        (.seq (.run [.dispatch]) (.seq (.jump true 0) .skip))
        (.seq (.jump false 1) .skip)) .skip))

def body : Code :=
  .seq (.run (.dispatch :: Loop.code.setup))
    (.seq (.loop Loop.code.head 4
      (.seq (.run Loop.code.body) (.seq inner .skip)))
      (.seq (.run Loop.code.tail) (.seq (.stop (some 3)) .skip)))

theorem parsed : decode program 9 13 = some body := by core_refl

#print axioms projection
#print axioms linked_services
#print axioms different
#print axioms declared
#print axioms parsed
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested
"""


def inputs(bundle, combined, nested):
    prior, extra, _, _ = control.inputs(bundle,combined)
    modules = {name:(HERE/(name+".lean")).read_text() for name in NAMES if name!="LoanControlNested"}
    modules["LoanControlNested"] = source(nested)
    targets = ["operation","straight","discharge","safe","derive","typed","interface_model",
               "arbitrary_body","from_bytes","Nested.projection","Nested.different","Nested.linked_services",
               "Nested.parsed","Nested.inner_rule","Nested.nested_valid","Nested.released","no_overflow",
               "no_underflow","initialized","has_loan","protected_inputs","declared_slot",
               "wrong_width","invalid_guard","no_uninitialized_return","no_escaping_jump","no_spin"]
    audit = machine.scalar.verified.theorem_audit(NAMES,[control.STRUCTURED+k for k in targets],
                                                   ["LoanControlNestedVC","LoanControlReject"])
    return {**prior,**extra}, modules, audit, (HERE/VM).read_text()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("nested","trace"):
        p.add_argument("--"+key,required=True,type=Path)
    for key in ("bundle","combined","kamotsu","observer"):
        p.add_argument("--"+key,type=Path)
    p.add_argument("--trusted",type=Path,action="append",default=[])
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--release",action="store_true")
    args=p.parse_args()
    if args.release:
        check(args.kamotsu and args.observer,"release requires the frozen tools")
        with TemporaryDirectory(prefix="loan-release-") as tmp:
            work=Path(tmp).resolve()
            controls=counter.produce(work,args.nested,args.kamotsu,args.observer,
                                     fixture=FIXTURE,mutations=MUTATIONS)
            result=counter.interpreter(work,args.nested,args.trace,verify=trace)
            print(validate(args.nested),result,controls)
        return
    check(args.bundle and args.combined,"specify both parent releases")
    prior, new, audit, vm=inputs(args.bundle,args.combined,args.nested)
    info=dict(prior=machine.digests(prior),modules=machine.digests(new),
              scripts=machine.digests(dict(vm=vm,audit=audit)),identity=validate(args.nested))
    rust=args.trace.read_bytes()
    if args.archive:
        raw=(args.archive/"report.json").read_bytes()
        check(digest(raw)==PIN,"wrong nested control report")
        report=json.loads(raw)
        lean=(args.archive/"executions.jsonl").read_bytes()
        check(report["inputs"]==info and
              report["comparison"]==control.loop.compare(rust,lean,trace) and
              report["mutations"]==control.loop.controls(rust,lean,trace),
              "nested execution or proof inputs changed")
        print("Matched 27 receipts, typed proof inputs and 511 recorded executions. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-typed-") as tmp:
        work=Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work,args.trusted,prior)
            print("Trusting",len(prior),"source-matched parent objects.",flush=True)
        else:
            machine.replay(work,prior,args.jobs)
        logs=machine.replay(work,new,args.jobs)
        checks=machine.execute(work,["--stdin"],audit)
        check(len(checks)==1 and checks[0].startswith("Audited "),"missing assumption audit")
        (work/VM).write_text(vm)
        output=machine.execute(work,["--run",VM,str(args.nested.resolve()/"core.json")])
        lean=("\n".join(output)+"\n").encode()
    result=dict(inputs=info,reports=logs,axioms=checks,trusted=len(prior) if args.trusted else 0,
                comparison=control.loop.compare(rust,lean,trace),
                mutations=control.loop.controls(rust,lean,trace))
    args.out.mkdir()
    (args.out/"executions.jsonl").write_bytes(lean)
    raw=machine.scalar.canonical(result)
    (args.out/"report.json").write_bytes(raw)
    print(*checks,result["comparison"],digest(raw))


if __name__=="__main__":
    main()
