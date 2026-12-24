"""Requalify the exact runtime checks and their Lean dependency closure."""
import argparse
from hashlib import sha256
import inspect
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import loan_machine as machine

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOFS = HERE.parent / "NativeProof"
PREFIX = "audit.NativeProof."
EXTRACTORS = ["runtime_" + n + ".py" for n in ("arithmetic","frames","rvalues","entry","refinement")]
PIN = "ec933f3323306b8f5da0094b3832aec4dbf6976c78e2a4ab39455b15cd44da99"


def check(test, message):
    if not test:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def closure():
    graph = {}

    def visit(mod):
        if mod in graph:
            return
        check(mod.startswith(PREFIX), "unexpected local import " + mod)
        source = (ROOT / "formal/lean" / machine.loans.proof.file(mod)).read_text()
        graph[mod] = source
        for dep in machine.scalar.imports(source):
            visit(dep)

    visit(PREFIX + "RuntimeRefinement")
    check(len(graph) == 43,"different proof closure")
    return graph


def files(graph):
    paths = [PROOFS/f for f in EXTRACTORS +
             ["runtime_arithmetic.rs","rust_lexical.py","source_mutations.py","CoreDecode.lean"]]
    for crate in ("makoto-core","makoto-interp"):
        paths.extend((ROOT/"crates"/crate/"src").rglob("*.rs"))
    paths.append(ROOT/"crates/kamotsu/src/native_proof/kernel.rs")
    paths.extend(ROOT / "formal/lean" / machine.loans.proof.file(k) for k in graph)
    return {str(p.relative_to(ROOT)):p.read_bytes() for p in paths}


def inputs(snapshot):
    reader = (HERE/"frame_replay.py").read_bytes()
    text = re.sub(rb'^PIN = "[0-9a-f]*"$', b'PIN = ""', reader, flags=re.MULTILINE)
    tools = [machine.replay,machine.loans.proof.file,machine.scalar.imports,machine.scalar.canonical]
    return dict(sources={key:digest(raw) for key,raw in snapshot.items()},
                driver=digest(text),
                helpers={f.__name__:digest(inspect.getsource(f).encode()) for f in tools})


def audit(script, folder, *args):
    child = subprocess.run([sys.executable,"-OBS",script,*args],cwd=folder,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           env=dict(os.environ,LEAN_NUM_THREADS="1"))
    check(child.returncode == 0,script+" failed\n"+child.stdout[-3200:].decode())
    return child.stdout


def validate(source,report,logs,graph):
    check(report["inputs"] == source,"reviewed inputs changed")
    check(report["logs"] == {k:digest(v) for k,v in logs.items()},"different recorded logs")
    check(set(logs) == {"proof.json","mutations.txt",*(s+".txt" for s in EXTRACTORS)},
          "incomplete logs")
    proof = json.loads(logs["proof.json"])
    check(proof.keys() == graph.keys(),"proof modules")
    for mod,value in proof.items():
        check(value["source"] == digest(graph[mod].encode()) and
              value["lean"] == value["leanchecker"] == 0,"inconsistent proof status")
        check(not any("sorryAx" in line or "error:" in line for line in value["output"]),
              "proof errors")
    mutations = logs["mutations.txt"].decode().splitlines()
    check(sum(l.startswith("Extraction refused (") for l in mutations) == 25 and
          sum(l.startswith("Mutation rejected by RuntimeRefinement:") for l in mutations) == 5 and
          mutations.count("Same model (a rejection before the call)") == 1,"mutation coverage")
    print("Matched five source checks, 43 Lean modules, 25 extraction refusals and five failed proofs.")


def fresh(work, jobs, graph, snapshot, source):
    work.mkdir()
    tree = work/"project"
    for key,raw in snapshot.items():
        p = tree/key
        p.parent.mkdir(exist_ok=True,parents=True)
        p.write_bytes(raw)
    folder = tree/PROOFS.relative_to(ROOT)
    logs = {s+".txt":audit(s,folder) for s in EXTRACTORS}
    for result in logs.values():
        print(result.decode().strip(),flush=True)

    # source_mutations.py reads these objects and rebuilds changed modules
    # in distinct temporary directories. No package dependencies are needed.
    build = tree/"formal/lean/.lake/build/lib/lean"
    build.mkdir(parents=True)
    verified = machine.replay(build,graph,jobs)
    proof = {mod:dict(source=digest(graph[mod].encode()),lean=0,leanchecker=0,output=result)
             for mod,result in verified.items()}
    logs["proof.json"] = machine.scalar.canonical(proof)
    logs["mutations.txt"] = audit("runtime_refinement.py",folder,"--mutations")
    report = dict(inputs=source,logs={k:digest(v) for k,v in logs.items()})
    validate(source,report,logs,graph)
    check(files(closure()) == snapshot and inputs(snapshot) == source,"inputs changed during replay")
    check(all((tree/key).read_bytes() == raw for key,raw in snapshot.items()),"snapshot changed")
    dest = work/"logs"
    dest.mkdir()
    for key,raw in logs.items():
        (dest/key).write_bytes(raw)
    raw = machine.scalar.canonical(report)
    (work/"report.json").write_bytes(raw)
    print(digest(raw),flush=True)
    check(digest(raw) == PIN,"changed frame audit report")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--work",type=Path)
    ap.add_argument("--jobs",type=int,default=1,choices=(1,2))
    args = ap.parse_args()
    graph = closure()
    snapshot = files(graph)
    source = inputs(snapshot)
    if args.archive:
        raw = (args.archive/"report.json").read_bytes()
        check(digest(raw) == PIN,"wrong frame audit report")
        logs = {p.name:p.read_bytes() for p in (args.archive/"logs").iterdir()}
        validate(source,json.loads(raw),logs,graph)
        print("No toolchain executed.")
        return
    fresh(args.work.resolve(),args.jobs,graph,snapshot,source)


if __name__ == "__main__":
    main()
