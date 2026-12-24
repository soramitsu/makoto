"""Apply all 27 typed obligations on the corresponding paths of the nested release."""
import argparse
import json
from pathlib import Path

import loan_cold as cold
import loan_lengths as lengths
import loan_nested_binding as binding

machine, nested, check = binding.machine, binding.nested, binding.check
canonical, digest = cold.canonical, cold.digest
PROOFS = ["LoanNested"+name for name in ("Steps","Edges","Join","Derive","Family","Used")]
NAMES = """Input.typed entry guard_true returns helper body on_break on_continue iteration
nested restart derive from_goals Join.seq Join.choose family substitution use_claims published
cannot_break cannot_escape cannot_return cannot_reset cannot_spin""".split()
PIN = "6d0d388f023de75e0756bcaadc2fda8a272143f3d559ab48405c8298a067e32a"


def proof_inputs(bundle, root):
    parents, _, _, _ = cold.projection(bundle,root)
    sources = parents.copy()

    def include(group):
        for name,text in group.items():
            check(sources.setdefault(name,text)==text,"different parent source "+name)

    before, extra, _, _ = lengths.projection(bundle/"ownership",root,root/"lengths")
    include(before)
    include(extra)
    include({"LoanControlReject":(machine.HERE/"LoanControlReject.lean").read_text()})
    prior, new, _ = binding.compose(bundle,root/"combined",root/"nested",root/"nested-observed.json.gz")
    include(prior)
    include(new)
    check(not set(PROOFS).intersection(sources),"duplicate proof")
    include({name:(machine.HERE/(name+".lean")).read_text() for name in PROOFS})
    closure=machine.closure(sources,[PROOFS[-1]])
    check(set(PROOFS)<=set(closure),"incomplete flow proof")
    prefix = nested.control.STRUCTURED+"Nested.Steps."
    audit=machine.scalar.verified.theorem_audit(PROOFS,[prefix+k for k in NAMES],[PROOFS[-1]])
    return ({k:v for k,v in closure.items() if k in parents},
            {k:v for k,v in closure.items() if k not in parents},audit)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle",type=Path,required=True)
    p.add_argument("--dispatch",type=Path,required=True)
    p.add_argument("--checked",type=Path,action="append",default=[],
                   help="reuse a local object tree from the checked 516-module run")
    p.add_argument("--jobs",type=int,choices=(1,2),default=1)
    modes=p.add_mutually_exclusive_group(required=True)
    modes.add_argument("--work",type=Path)
    modes.add_argument("--archive",type=Path)
    opts=p.parse_args()
    prior,new,audit=proof_inputs(opts.bundle.resolve(),opts.dispatch.resolve())
    print("Dependencies from cold set",len(prior),"additional modules",len(new),flush=True)
    info=dict(prior=machine.digests(prior),extra=machine.digests(new),audit=digest(audit.encode()),
              binding=binding.PIN,negative=binding.ALTERED,release=nested.ARCHIVE)
    if opts.archive:
        check(not opts.checked,"offline check needs no object tree")
        raw=(opts.archive/"report.json").read_bytes()
        check(digest(raw)==PIN and json.loads(raw)["inputs"]==info,"different flow audit")
        print("Matched all claim applications and negative controls. No Lean execution.")
        return
    tree=opts.work.resolve()
    tree.mkdir()
    if opts.checked:
        machine.load_dependencies(tree,opts.checked,prior)
    else:
        machine.replay(tree,prior,opts.jobs)
    reports=machine.replay(tree,new,opts.jobs)
    checked=machine.execute(tree,["--stdin"],audit)
    check(len(checked)==1 and checked[0].startswith("Audited "),"expected kernel audit")
    binding.negative(tree)
    raw=canonical(dict(inputs=info,logs=reports,assumptions=checked))
    (tree/"report.json").write_bytes(raw)
    print(*checked,digest(raw))


if __name__=="__main__":
    main()
