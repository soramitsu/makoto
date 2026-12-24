"""Rebuild the symbolic prefix and invariant rules and reject altered proofs."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from raw_data import HERE, check, control, digest, machine, sources

MODULES = ["DataPrefix","DataInvariant","DataInstance","DataSafe","DataRelations"]
CONCLUSIONS = ["Makoto.S1.Raw.Data." + name for name in """
Prefix.tentative Prefix.preserved Prefix.locateFailure Prefix.beforeFailure
Invariant.total Invariant.contract Invariant.forInputs Example.one Example.two
Example.certificate Example.allPairs Example.reversed
Prefix.reaches Prefix.noFault Prefix.resume Prefix.onlyExhausted""".split()]
CONCLUSIONS.extend("Makoto.S1.Raw.Relational."+name for name in
                   "invariant projectsCut sound complete total result forBytes reject concrete".split())
AUDIT = machine.scalar.verified.theorem_audit(MODULES,CONCLUSIONS,["DataSafe","DataInstance","DataRelations"])


def reject(work, source, old, new, label):
    check(source.count(old) == 1,"mutation site changed")
    # Check through the certificate, before subsequent theorems that depend on it.
    candidate = source[:source.index("theorem allPairs")].replace(old,new)
    failure(work, candidate, "theorem certificate", "Data.Example", label)


def failure(work, candidate, theorem, namespace, label):
    first_line = candidate[:candidate.index(theorem)].count("\n")+1
    end_line = candidate.count("\n")+1
    filename = label+".lean"
    (work/filename).write_text(candidate+"end Makoto.S1.Raw."+namespace+"\n")
    r = subprocess.run(["lean","-j1","-s131072","-M6800",filename],cwd=work,
                       env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1"),
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    errors = re.findall(re.escape(filename)+r":(\d+):\d+: error",r.stdout)
    check(r.returncode != 0 and errors and all(first_line <= int(x) <= end_line for x in errors),
          f"expected a failed certificate in {filename}\n{r.stdout[-1800:]}")
    print("Certificate rejected for",label,flush=True)


PIN = "2d8af31f7a8fa4875b3e45c8d6415f83cf3be261203ed3603ddabedc04217e76"
EXPECTED = ["Audited 105 theorem declarations.", "Certificate rejected for DoubleDrop",
            "Certificate rejected for ReversedOrder", "Certificate rejected for IgnoreFault"]


def record(modules, lines):
    checks = lines[:-len(EXPECTED)]
    check(lines[len(checks):]==EXPECTED and len(checks)==len(modules)==25
          and sorted(checks)==sorted("Checking "+name for name in modules),
          "unexpected module, audit or mutation transcript")
    data = dict(sources=machine.digests(modules), audit=digest(AUDIT.encode()), checks=sorted(checks),
                observations=EXPECTED)
    return (json.dumps(data,sort_keys=True,indent=2)+"\n").encode()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path)
    mode.add_argument("--archive",type=Path)
    ap.add_argument("--checked",type=Path,help="reuse prior data replay Lean objects")
    ap.add_argument("--jobs",type=int,default=2,choices=(1,2))
    args = ap.parse_args()
    previous = {**control.sources(),**sources()}
    new = {name:(HERE/(name+".lean")).read_text() for name in MODULES}
    if args.archive:
        check(not args.checked,"--checked requires fresh replay")
        raw = (args.archive/"report.json").read_bytes()
        check(digest(raw)==PIN,"changed invariant report")
        report = json.loads(raw)
        check(raw==record(previous|new,report["checks"]+report["observations"]),
              "changed invariant proof or audit")
        print("Matched 25 modules, 105 audited declarations and three rejected certificates.")
        return
    work = args.work.resolve()
    work.mkdir()
    if args.checked:
        machine.load_dependencies(work,[args.checked],previous)
    else:
        machine.replay(work,previous,args.jobs)
    machine.replay(work,new,args.jobs)
    result = machine.execute(work,["--stdin"],AUDIT)
    check(result==EXPECTED[:1],"different assumption audit")
    print(*result,flush=True)
    reject(work,new["DataInstance"],"dropStmt 1, retStmt","dropStmt 0, retStmt","DoubleDrop")
    reject(work,new["DataInstance"],"t.retired = [b,a]","t.retired = [a,b]","ReversedOrder")

    relation = new["DataRelations"]
    prefix = relation[:relation.index("theorem invariant")]
    check(prefix.count("| none => False")==1,"changed fault guard")
    candidate = prefix.replace("| none => False","| none => True")
    candidate += relation[relation.index("theorem reject"):relation.index("abbrev Local")]
    failure(work,candidate,"theorem reject","Relational","IgnoreFault")
    files = previous|new
    raw = record(files,["Checking "+k for k in files]+EXPECTED)
    check(digest(raw)==PIN,"changed proof or audit")
    (work/"report.json").write_bytes(raw)


if __name__ == "__main__":
    main()
