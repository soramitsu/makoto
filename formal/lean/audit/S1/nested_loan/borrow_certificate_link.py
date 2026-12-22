#!/usr/bin/env python3
"""Check the kernel-reduced identities and release links for the six final-index loans."""
import argparse
from collections import defaultdict
from contextlib import redirect_stdout
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import borrow_certificate as baseline
import borrow_cert_link as link
from borrow_certificate import chain, obs, proof, tags


def pretty(data):
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()


def identify(bundle, cases):
    groups = defaultdict(list)
    releases = []

    def add(domain, data, expected):
        if obs.tagged(domain, data) != expected:
            raise ValueError(f"wrong {domain} tag")
        groups[domain].append(data)
        return {"bytes": len(data), "tag": expected}

    for k, case in cases.items():
        raw = (bundle / f"certificate/observed/Index{k}/arith.ofuda").read_bytes()
        doc = json.loads(raw)
        tool, rows = doc["toolchain"], doc["obligations"]
        claims = []
        for item, receipt in zip(case["rows"], rows, strict=True):
            g = item["goal"]
            text = g["statement"]
            if (g["id"], g["digest"]) != (receipt["id"], receipt["goal"]):
                raise ValueError("different declaration order or identity")
            claims.append({"id": g["id"], "statement_sha256": sha256(text.encode()).hexdigest(),
                           "goal": add("goal", link.goal(doc, text), receipt["goal"]),
                           "evidence": add("evidence", item["data"], receipt["evidence"])})
        block = obs.canonical(dict(definitions=doc["definitions"], goals=[[r["id"], r["goal"]] for r in rows],
                                   kernel=tool["build"], prelude=tool["prelude"], support=[]))
        releases.append({
            "index": k, "ofuda": add("ofuda", raw, "sha256:" + obs.OFUDA[k]),
            "core": add("core", case["raw"], doc["core"]),
            "definitions": add("definitions", (chain.HERE / "Definitions.lean.inc").read_bytes(),
                               doc["definitions"]),
            "prelude": add("prelude", obs.identity.PRELUDE.read_bytes(), tool["prelude"]),
            "base": add("base", block, doc["base"]), "build": tool["build"], "rows": claims})
    unique = {d: set(xs) for d, xs in groups.items()}
    if {d: len(xs) for d, xs in unique.items()} != {
            "core": 6, "definitions": 1, "prelude": 1, "ofuda": 6, "goal": 26, "base": 6, "evidence": 96}:
        raise ValueError("different distinct tagged payloads")
    counts = {}
    for domain, xs in unique.items():
        framed = [len(x) + len(f"makoto.{domain}.v1\0".encode()) for x in xs]
        counts[domain] = {"bindings": len(groups[domain]), "distinct": len(xs),
                          "payload_bytes": sum(map(len, xs)), "framed_bytes": sum(framed),
                          "padded_blocks": sum((x+72)//64 for x in framed)}
    return releases, counts


def prior(bundle):
    folder = bundle / "certificate"
    result = baseline.qualify(bundle, folder)
    _, cases, support, extension, digests, _ = result
    base = baseline.manifest(bundle, folder, *result)
    if (folder / "report.json").read_bytes() != pretty(base):
        raise ValueError("different baseline observations or Lean source")
    sources, names = tags.generate(cases)
    tags.validate(bundle / "certificate-tags", base, sources, names, baseline.validate_log, False)
    return cases, (support, extension, digests, sources)


def closed(stages, imports):
    seen = set()
    for sources in [*imports, *stages.values()]:
        if set(sources) & seen:
            raise ValueError("module appears more than once")
        seen.update(sources)
        for name, text in sources.items():
            missing = set(proof.deps(text)) - seen
            if missing:
                raise ValueError(f"unaccounted imports for {name}: {sorted(missing)}")


def check_sources(tree, stages, imports):
    for group in [*imports, *stages.values()]:
        for name, source in group.items():
            path = tree / proof.file(name)
            if path.read_bytes() != source.encode() or not path.with_suffix(".olean").is_file():
                raise ValueError(f"changed Lean source or missing object for {name}")


def check_report(bundle, folder, cases, stages, names, save):
    logs = ["version.log", *(key + ".log" for key in stages)]
    need = set(logs) if save else {*logs, "report.json"}
    if {f.name for f in folder.iterdir()} != need:
        raise ValueError("unexpected identity proof evidence files")
    if not (folder / "version.log").read_text().startswith("Lean (version 4.30.0,"):
        raise ValueError("wrong Lean toolchain")
    sources = {}
    for key, modules in stages.items():
        baseline.validate_log(folder / (key + ".log"), modules)
        sources.update({proof.file(n): proof.digest(s) for n, s in modules.items()})
    releases, counts = identify(bundle, cases)
    report = {
        "prerequisites": {n: obs.sha(bundle / n / "report.json") for n in ("certificate", "certificate-tags")},
        "modules": sources, "conclusions": names,
        "releases": releases, "counts": counts,
        "files": {n: obs.sha(folder / n) for n in logs}}
    dump = pretty(report)
    target = folder / "report.json"
    if save:
        obs.write(target, dump)
    elif target.read_bytes() != dump:
        raise ValueError("altered release tags, module sources, audit list or logs")
    distinct = sum(row["distinct"] for row in counts.values())
    bindings = sum(row["bindings"] for row in counts.values())
    print(f"Matched {len(releases)} Ofudas, {bindings} ordered bindings and {distinct} distinct payloads "
          f"including the original evidence tags.")
    print(f"Matched {len(sources)} additional Lean modules and {len(names)} audited conclusions.")


def replay(bundle, stages, imports, jobs, save):
    version = subprocess.check_output(["lean", "--version"])
    if not version.startswith(b"Lean (version 4.30.0,"):
        raise ValueError("expected Lean 4.30.0")
    if save:
        save.mkdir()
        obs.write(save / "version.log", version)
    with TemporaryDirectory(prefix="makoto-loan-bind-") as temp:
        tree = Path(temp)
        support, extension, digests, sources = imports
        baseline.rebuild(tree, bundle, bundle / "certificate", support, extension, digests, jobs)
        tags.check(tree, sources, jobs, None)
        for name, modules in stages.items():
            if save:
                print(f"Replaying {len(modules)} modules for {name}", flush=True)
                with (save / (name + ".log")).open("x") as log, redirect_stdout(log):
                    proof.check(tree, modules, jobs)
            else:
                proof.check(tree, modules, jobs)
        check_sources(tree, stages, imports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True, help="published nested-loan evidence root")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", action="store_true", help="start fresh and replay all Lean modules")
    mode.add_argument("--save", type=Path, help="rerun Lean and write new identity evidence to a fresh folder")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    parser.add_argument("--emit", type=Path, help="write the checked Lean sources to a fresh directory")
    args = parser.parse_args()
    bundle = args.bundle.resolve(strict=True)
    folder = args.save.resolve() if args.save else bundle / "certificate-link"
    cases, imports = prior(bundle)
    stages, names = link.stages(bundle, cases)
    closed(stages, imports)
    if args.replay or args.save:
        replay(bundle, stages, imports, args.jobs, folder if args.save else None)
    check_report(bundle, folder, cases, stages, names, bool(args.save))
    if args.emit:
        args.emit.mkdir()
        for group in [*imports, *stages.values()]:
            for name, text in group.items():
                obs.write(args.emit / proof.file(name), text.encode())
        print(f"Wrote the verified source inventory to {args.emit}")


if __name__ == "__main__":
    main()
