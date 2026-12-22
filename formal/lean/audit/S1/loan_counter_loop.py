"""Replay the direct loop semantics and compare with real Rust executions."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_counter as counter
import loan_machine as machine

HERE = Path(__file__).resolve().parent
check, digest = counter.require, counter.digest
MODULES = ["LoanCounter"+s for s in ("Loop","Iterations","Total","Safety","Valid")]
MAIN = "LoanCounterDifferential.lean"
TARGETS = ("actual_code", "invoke", "finish", "iterate", "exact_cycle", "direct",
           "wp_iff", "invariant_at", "total_wp", "rules", "certified", "resume", "source")


def inputs(bundle, combined):
    counter.validate(combined)
    parents = machine.closure(machine.parents(bundle), ("CoreVCMixedCaller","BorrowCertLinked","AxiomCheck"))
    helper, _, _, _ = machine.extension(parents,combined)
    prior = machine.closure({**parents,**helper}, ["LoanMachineSuspend"])
    modules = {name:(HERE/(name+".lean")).read_text() for name in MODULES}
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [machine.PREFIX+"Combined.Loop."+n for n in TARGETS], [MODULES[-1]])
    vm = (HERE/MAIN).read_text()
    return prior, modules, audit, vm


def compare(rust, lean, verify=counter.check_trace):
    stats = verify(rust)
    rows = json.loads(rust)
    actual = list(map(json.loads,lean.splitlines()))
    expected = [[f,n,v]+before+after for f,n,_,_,before,v,after in rows]
    check(len(actual) == len(expected) and all(
        type(row) is list and len(row) == 59 and all(type(x) is int for x in row) for row in actual),
        "wrong differential trace format")
    for i,(r,l) in enumerate(zip(expected,actual,strict=True)):
        check(l == r, f"execution diverged in call {i}, input {r[:2]}")
    return dict(**stats, lean=digest(lean), comparisons=len(rows), bytes_written=28*len(rows))


def controls(rust, lean, verify=counter.check_trace):
    lines = lean.splitlines()
    for j in [0,1,2,3,30,31,44,45,58]:
        bad = json.loads(lines[255])
        bad[j] ^= 1
        try:
            compare(rust,b"\n".join([*lines[:255],json.dumps(bad).encode(),*lines[256:]]),verify)
        except ValueError as e:
            check("diverged in call 255" in str(e), "unexpected alteration failure")
            continue
        raise ValueError("accepted incorrect call, input, result or mutation")
    return 9


def qualify(project, vm_name, pin, description):
    p = argparse.ArgumentParser(description=description)
    for key in ("bundle","combined","trace"):
        p.add_argument("--"+key,required=True,type=Path)
    p.add_argument("--trusted",type=Path,action="append",default=[],
                   help="reuse local checked dependencies after comparing their regenerated sources")
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args = p.parse_args()
    prior, modules, audit, vm = project(args.bundle,args.combined)
    rust = args.trace.read_bytes()
    info = dict(prior=machine.digests(prior),modules=machine.digests(modules),
                auxiliary=machine.digests(dict(vm=vm,audit=audit)), release=counter.ARCHIVE)
    if args.archive:
        raw = (args.archive/"report.json").read_bytes()
        check(digest(raw) == pin, "unrecognized proof report")
        recorded = json.loads(raw)
        lean = (args.archive/"executions.jsonl").read_bytes()
        check(recorded["inputs"] == info and recorded["comparison"] == compare(rust,lean) and
              controls(rust,lean) == recorded["mutations"], "input or differential mismatch")
        print("Checked the recorded proof inputs and all 511 comparisons without invoking Lean.")
        return
    with TemporaryDirectory(prefix="loan-loop-") as tmp:
        work = Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work,args.trusted,prior)
            print("Trusting",len(prior),"source-matched parent objects.",flush=True)
        else:
            machine.replay(work,prior,args.jobs)
        logs = machine.replay(work,modules,args.jobs)
        checked = machine.execute(work,["--stdin"],audit)
        check(len(checked) == 1 and checked[0].startswith("Audited "), "missing assumption audit")
        (work/vm_name).write_text(vm)
        output = machine.execute(work,["--run", vm_name, str(args.combined.resolve()/"core.json")])
        lean = ("\n".join(output)+"\n").encode()
    result = dict(inputs=info,reports=logs,axioms=checked,trusted=len(prior) if args.trusted else 0,
                  comparison=compare(rust,lean),mutations=controls(rust,lean))
    args.out.mkdir()
    (args.out/"executions.jsonl").write_bytes(lean)
    raw = machine.scalar.canonical(result)
    (args.out/"report.json").write_bytes(raw)
    print(*checked, result["comparison"], digest(raw))


PIN = "93a2fd785667c69edb7100abf7761261be663ae44ef235310c6df979287e757d"


def main():
    qualify(inputs, MAIN, PIN, __doc__)


if __name__ == "__main__":
    main()
