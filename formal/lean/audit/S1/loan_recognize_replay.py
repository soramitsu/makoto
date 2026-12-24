"""Consolidate the resumed recognizer build, or compare its sealed receipts offline."""
from argparse import ArgumentParser
from contextlib import redirect_stdout
from graphlib import TopologicalSorter
from hashlib import file_digest, sha256
from io import StringIO
import json
from pathlib import Path
import re

import loan_recognize as recognize

# SHA-256 of the completed run's report. The 192 diagnostics are independently
# fixed by the matching subsets of the earlier dispatch module reports.
PIN = "ec4670423c22d0f172f784432bb2d99096d89f685a8b952cf0908032af9b2350"
PRIOR = "5f78a5ca40c7197dac5577590b528b4f9b6bd51b7188500749d93ff4de15d3d9"
NEXT = "6ad14512e109771589ac8308ac8c6f06a3a425ba1a3193ab997cd34cfa4968ba"
RESUME = "0d5bb3b0555cab1daeb457813c115cc8b2d11bb234dba3932d5bc36c56523e67"
START = "ae9c8cdae750130912620a01d41a735bbffa10ef50e866999b2c236e07763cd1"
HEADER = b"olean\x02\x014.30.0".ljust(40,b"\0") + b"d024af099ca4bf2c86f649261ebf59565dc8c622"
FILES = ("resume.py", "fresh-recognizer.log", "recheck.log", "resume.log", "rechecked.json",
         "resumed-parents/prior.json", "resumed-parents/next.json", "resumed-acceptance/report.json")


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(data):
    return sha256(data).hexdigest()


def read(path):
    require(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    return path.read_bytes()


def sources(bundle, root):
    with redirect_stdout(StringIO()):
        old, new, audit, walk, vm = recognize.projection(bundle, root)
    original = read(root/"recognize/report.json")
    require(digest(original) == recognize.PIN, "unrecognized acceptance record")
    info = json.loads(original)
    def fingerprints(table):
        return {n: digest(s.encode()) for n,s in table.items()}

    inputs = dict(rules=recognize.rules.PIN, imports=fingerprints(old), proof=fingerprints(new),
                  scripts=fingerprints(dict(audit=audit, walk=walk, vm=vm)),
                  core={name: digest(read(root/name)) for name in recognize.FILES})
    require(info["inputs"] == inputs and info["vm"] == recognize.OUTPUTS and
            len(old) == 579 and len(new) == 7 and set(new) == set(info["reports"]),
            "changed recognizer inputs")
    edges = {}
    for name, source in (old | new).items():
        deps = re.findall(r"^import[ \t]+([\w.]+)[ \t]*$",source,re.M)
        edges[name] = [d for d in deps if d.split(".")[0] not in {"Lean","Init","Std"}]
        require(edges[name] == recognize.machine.scalar.imports(source), "ambiguous imports in "+name)
    order = tuple(TopologicalSorter(edges).static_order())
    seen = {"LoanRecognizeRefuse"}
    for name in reversed(order):
        if name in seen:
            require(name in edges, "unresolved import "+name)
            seen.update(edges[name])
    require(len(seen) == 586 and seen == set(edges), "detached module or unknown import")
    return inputs, edges, original


def receipts(records, inputs, edges, original):
    require(digest(records["resume.py"]) == RESUME and digest(records["fresh-recognizer.log"]) == START,
            "changed resumption driver or first attempt")
    require(digest(records["resumed-parents/prior.json"]) == PRIOR and
            digest(records["resumed-parents/next.json"]) == NEXT and
            records["resumed-acceptance/report.json"] == original, "changed stage record")
    prior = json.loads(records["resumed-parents/prior.json"])
    later = json.loads(records["resumed-parents/next.json"])
    parents = set(inputs["imports"])
    require(len(prior) == 387 and len(later) == 192 and set(prior).isdisjoint(later) and
            set(prior) | set(later) == parents, "incomplete parent partition")
    for group in (prior, parents):
        for name in group:
            require(set(edges[name]).issubset(group), "cross-stage dependency from "+name)
    rechecked = [[n,prior[n],"",""] for n in sorted(prior)]
    require(records["rechecked.json"] == (json.dumps(rechecked,indent=2,ensure_ascii=False)+"\n").encode(),
            "missing, changed or unsuccessful kernel recheck")
    for log, prefix, names, marker in (
        ("fresh-recognizer","Checking",set(prior)|{"BorrowCertStartGoal13"},"579 parents and 7 new modules."),
        ("resume","Checking",later,"completed parent compilation and kernel replay 192"),
        ("recheck","Rechecked",prior,"Rechecked prior 387")):
        lines = records[log+".log"].decode().splitlines()
        require(lines.count(marker) == 1 and sorted(x for x in lines if x.startswith(prefix+" ") and
                x != marker) == sorted(prefix+" "+n for n in names), "incomplete log for "+log)
    return prior


def inspect(tree, expected, object_names, links=None, extras=None):
    # No undeclared files or directories that redirect the proof search path.
    require(tree.is_dir() and not tree.is_symlink(), "wrong proof tree "+str(tree))
    names = set()
    for path in tree.rglob("*"):
        if path.is_dir():
            require(not path.is_symlink(), "redirected directory "+str(path))
        else:
            names.add(path.relative_to(tree).as_posix())
    files = {n.replace(".","/")+".lean": sha for n,sha in expected.items()} | (extras or {})
    require(names == set(files) | {n.replace(".","/")+".olean" for n in object_names},
            "wrong file inventory in "+str(tree))
    for rel, sha in files.items():
        require(digest(read(tree/rel)) == sha, "source or input mismatch "+str(tree/rel))
    result = {}
    for name in sorted(object_names):
        rel = name.replace(".","/")+".olean"
        path = tree/rel
        require(path.is_file(), "missing object "+name)
        if path.is_symlink():
            require(links and path.resolve(strict=True) == links/rel, "unexpected object link "+name)
        with path.open("rb") as stream:
            require(stream.read(len(HEADER)) == HEADER, "wrong Lean object format "+name)
            stream.seek(0)
            result[name] = file_digest(stream,"sha256").hexdigest()
    return result


def collect(work, prior, inputs, original):
    parents, new = inputs["imports"], inputs["proof"]
    tree = work/"resumed-parents/objects"
    require(inspect(work/"fresh-recognizer",parents,prior) == prior, "first objects changed")
    objects = inspect(tree, parents, parents)
    require(all(objects[n] == v for n,v in prior.items()), "resumed copy changed")
    extra = {"LoanRecognizeVM.lean": inputs["scripts"]["vm"], "report.json": digest(original),
             **inputs["core"]}
    final = inspect(work/"resumed-acceptance", parents|new, parents|new, tree, extra)
    require(all(final[n] == v for n,v in objects.items()), "acceptance used different parents")
    return final


def report(records, inputs, edges, prior, objects):
    require(set(objects) == set(edges) and all(re.fullmatch("[0-9a-f]{64}",h) for h in objects.values())
            and all(objects[n] == h for n,h in prior.items()), "invalid object inventory")
    sources = inputs["imports"] | inputs["proof"]
    stages = {n: ("rechecked" if n in prior else "resumed" if n in inputs["imports"] else "acceptance")
              for n in edges}
    data = dict(acceptance=recognize.PIN, headers=HEADER.hex(), source=sources, objects=objects,
                imports=edges, kernel=stages, records={k:digest(v) for k,v in records.items()},
                drivers={k:digest(read(Path(__file__).with_name(k))) for k in
                         ("loan_machine.py","loan_recognize.py","corevc_mixed.py")})
    return (json.dumps(data,sort_keys=True,indent=2)+"\n").encode()


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bundle",type=Path,required=True)
    p.add_argument("--dispatch",type=Path,required=True)
    p.add_argument("--out",type=Path,help="new directory for consolidated records")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--work",type=Path)
    args = p.parse_args()
    if bool(args.work) != bool(args.out):
        p.error("--work and --out must be supplied together")
    src = (args.work or args.archive).resolve()
    records = {name:read(src/name) for name in FILES}
    if args.archive:
        sealed = read(src/"report.json")
        require(digest(sealed) == PIN, "unrecognized replay report")
        required = set(FILES) | {"report.json"}
        files = {p.relative_to(src).as_posix() for p in src.rglob("*") if p.is_symlink() or not p.is_dir()}
        require(files == required, "unexpected replay archive member")
    inputs, edges, original = sources(args.bundle.resolve(),args.dispatch.resolve())
    prior = receipts(records,inputs,edges,original)
    if args.archive:
        objects = json.loads(sealed)["objects"]
    else:
        objects = collect(src,prior,inputs,original)
    raw = report(records,inputs,edges,prior,objects)
    if args.archive:
        require(raw == sealed, "changed source, dependency or replay record")
        print("Matched the sealed digest inventory and kernel records offline.")
    else:
        require(not PIN or digest(raw) == PIN, "live output differs from sealed replay")
        args.out.mkdir()
        for name,data in {**records,"report.json":raw}.items():
            path = args.out/name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
        print("Validated all live objects. Replay SHA-256",digest(raw))
    print("586 modules, 387 rechecked, 192 resumed, 7 acceptance modules.")


if __name__ == "__main__":
    main()
