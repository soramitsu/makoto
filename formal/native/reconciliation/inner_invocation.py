"""Prove defined argument vectors at every reached inner execution call."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import inner_join
import inner_primitive
import inner_realized
import inner_replies
import operand_proofs as proof
from open_operands import dims,check,read
import execution_sites

REPORT = "58572db33cc7f1fe98acfc5513841588f570e6485be12dc78c2e7ec115fc818f"
PINS = dict(realized=inner_realized.REPORT,primitive=inner_primitive.REPORT,
            join=inner_join.REPORT,replies=inner_replies.REPORT)
IMPORTS = "import InnerInvocation\nopen NiuePay"
FALSE = ["InnerEntry.names.length = 23",
         "InnerPrimitive.low true 0 = 1",
         "InnerPrimitive.encoding ⟨true,false,0⟩ true = 2",
         "InnerGuarded.inventory.length = 70",
         "InnerCoverage.ver 110 = (true,true)",
         "InnerCoverage.slot (InnerCoverage.guardCell InnerGuarded.q0 0 rfl) = (false,4068)",
         "InnerCoverage.ready InnerCoverage.ver (.plain true 841) = true"]


def parents(a):
    files = {}
    for label,pin in PINS.items():
        _,data = dims.pinned(getattr(a,label),pin)
        for k,v in data.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"conflicting "+k)
    dims.pinned(a.operands/"sites",execution_sites.REPORT)
    for name in ("InnerExpandRealized","InnerMaskRealized","InnerEntry"):
        check(name not in files,"duplicate entry import")
        files[name] = (proof.HERE/(name+".lean")).read_text()
    return files


def sources(a):
    import inner_coverage
    files = parents(a)
    for k,v in inner_coverage.generate(a.operands,a.join,a.replies).items():
        check(k not in files,"duplicate proof source")
        files[k] = v
    files["InnerInvocation"] = (proof.HERE/"InnerInvocation.lean").read_text()
    return files


def seal(a,files,logs,parents=PINS,expected_pin=REPORT,controls=FALSE,label="Invocation"):
    report = dict(parents=parents,sites=execution_sites.REPORT,logs=logs,negative=controls,
                  audited=proof.validate(files,logs),decoders=3909,calls=11235,positions=74449,
                  files={k+".lean":proof.digest(v.encode()) for k,v in files.items()})
    raw = proof.serialized(report)
    pin = proof.digest(raw)
    print(label,pin,len(files),"modules",report["audited"],"declarations",flush=True)
    check(pin==expected_pin,label+" report")
    expected = {k+".lean":v.encode() for k,v in files.items()}
    expected["report.json"] = raw
    if a.archive:
        check({p.name for p in a.archive.iterdir()}==expected.keys(),label+" inventory")
        for k,v in expected.items():
            check(read(a.archive/k,16<<20)==v,"different "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in expected.items():
            (a.out/k).write_bytes(v)


def replay(a,build,parents,expected_pin,imports,controls,label):
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    files = build(a)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,expected_pin))["logs"]
    else:
        with TemporaryDirectory() as temp:
            work = Path(temp)/"proof"
            lean = a.lean_bin.resolve()
            logs = proof.base.dispatch_audit.replay(files,work,lean,a.jobs)
            proof.reject(work,lean,imports,controls)
    seal(a,files,logs,parents,expected_pin,controls,label)


def options(doc,names):
    p = argparse.ArgumentParser(description=doc)
    for k in names:
        p.add_argument("--"+k,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,5),default=3)
    return p.parse_args()


def main():
    a = options(__doc__,("operands",*PINS))
    replay(a,sources,PINS,REPORT,IMPORTS,FALSE,"Invocation")


if __name__=="__main__":
    main()
