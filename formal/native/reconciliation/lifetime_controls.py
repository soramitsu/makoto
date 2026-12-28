#!/usr/bin/env python3
"""Run local Lean on the negative controls selected by the Makoto checker."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_archive, projection_verify as audit
else:
    import caller_archive
    import projection_verify as audit


def dependency_controls(build):
    """The long names in this release also exercise wrapped Lean reports."""
    name = "LifetimeStack"
    filename = name + ".log"
    read = audit.base.caller.base.count_verify.checked
    original = (build / filename).read_text()
    modules = audit.PLAN["lifetime"]["modules"]
    lines = read(name, build, prints=modules)
    flat = "\n".join(lines) + "\n"

    # Exercise the production reader with a one-module inventory. Keep
    # the earlier independent reader as the oracle for normalized lines.
    def native_lines(text):
        ns, printed = modules[name]
        parent = {"bridge-report.json": "parent"}
        files = {**parent, filename: "log", name + ".lean": "source", name + ".olean": "object"}
        observation = dict(namespace=ns, printed=printed, log=text, source="source")
        request = dict(previous=parent, parent="bridge", files=files,
                       modules={name: observation}, machine={})
        result = json.loads(audit.native("report", "lifetime", request))
        return result["modules"][name]["theorems"]

    audit.require(native_lines(original) == lines == native_lines(flat), "dependency readers disagree")
    audit.require("propext,\n Classical.choice,\n Quot.sound]" in original and flat != original,
                  "no wrapped dependency list")
    variants = {
        "admitted proof": original.replace("Classical.choice", "sorryAx", 1),
        "additional dependency": original.replace("Quot.sound]", "Quot.sound, unsafeCast]", 1),
        "hidden continuation": original.replace("\n Classical.choice", "\n hidden\n Classical.choice", 1),
        "unexpected order": original.replace("propext,\n Classical.choice", "Classical.choice,\n propext", 1),
        "wrong theorem": original.replace(".entered'", ".other'", 1),
        "duplicate report": original + lines[0] + "\n",
        "missing report": "\n".join(lines[1:]) + "\n",
    }
    with TemporaryDirectory(prefix="lifetime-reports-") as tmp:
        path = Path(tmp) / filename
        path.write_text(flat)
        audit.require(read(name, path.parent, prints=modules) == lines, "unwrapped dependency list")
        for label, text in variants.items():
            audit.require(text != original, "ineffective edit " + label)
            path.write_text(text)
            try:
                read(name, path.parent, prints=modules)
            except ValueError as exc:
                audit.require("output count" in str(exc) or "unexpected dependencies" in str(exc),
                              "unexpected diagnostic for " + label)
            else:
                raise ValueError("accepted " + label)
            try:
                native_lines(text)
            except ValueError as exc:
                audit.require("invalid proof extension" in str(exc), "unexpected refusal for " + label)
            else:
                raise ValueError("Makoto accepted " + label)
    return list(variants)


def exercise(build, lean_bin, jobs=1, *, stage="lifetime"):
    edits = json.loads((audit.SERIES / (stage + ".json")).read_bytes())
    prints = audit.PLAN[stage]["modules"]
    audit.require(len({e[2] for e in edits}) == len(edits), "duplicate control")
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))
    lean = lean_bin.resolve() / "lean"

    def check(edit):
        module, _, label = edit[:3]
        name = module + ".lean"
        ns, printed = prints[module]
        request = dict(namespace=ns, printed=printed, edit=edit)
        data = (build / name).read_bytes()
        if stage in ("boundary", "refill"):
            data = data.decode().replace("\r\n", "\n").replace("\r", "\n").encode()
        else:
            audit.require(data == (audit.HERE / name).read_bytes(), "changed local proof " + module)
        first, last, source = audit.native("mutate", stage, request, data).split(b"\n", 2)
        with TemporaryDirectory(prefix=stage + "-control-") as tmp:
            (Path(tmp) / name).write_bytes(source)
            proc = subprocess.run([lean, "-j1", "-s65536", "--json", "-DautoImplicit=false",
                                   "-DwarningAsError=true", name], cwd=tmp, env=env,
                                  text=True, capture_output=True)
        observation = dict(first=int(first), last=int(last), exit=proc.returncode,
                           stderr=bool(proc.stderr),
                           messages=[json.loads(line) for line in proc.stdout.splitlines()])
        try:
            return audit.native("diagnose", stage, request, audit.compact(observation)).decode()
        except Exception as exc:
            raise ValueError(f"unexpected outcome for {label}: {(proc.stderr + proc.stdout)[:800]}") from exc

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(check, edits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["projection", "boundary", *audit.IMAGES, "acquire"], default="lifetime")
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--lifetime", type=Path)
    parser.add_argument("--observed", type=Path)
    for key in ("rebuilt", "lean-bin"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5))
    args = parser.parse_args()
    if args.stage == "acquire":
        if args.lifetime is None or args.observed is None or args.archive is not None:
            parser.error("acquire requires --lifetime and --observed instead of --archive")
        if __package__:
            from . import acquire_verify
        else:
            import acquire_verify
        audit.separate_rebuild(args.lifetime, args.rebuilt)
        acquire_verify.check(args.lifetime, args.observed, args.rebuilt)
        changes = exercise(args.rebuilt, args.lean_bin, args.jobs or 3, stage="acquire")
        print(json.dumps({"lean": changes, "logs": dependency_controls(args.rebuilt)}, indent=2))
        raise SystemExit(0)
    if args.archive is None or args.lifetime is not None or args.observed is not None:
        parser.error("expected --archive")
    if args.stage == "lifetime":
        audit.separate_rebuild(args.archive, args.rebuilt)
    caller_archive.compare_proofs(args.archive / "proof", args.rebuilt)
    result = {}
    if args.stage == "lifetime":
        result["report_changes"] = dependency_controls(args.rebuilt)
    workers = args.jobs or (2 if args.stage in ("lifetime", "bridge") else 1)
    result["lean_changes"] = exercise(args.rebuilt, args.lean_bin, workers, stage=args.stage)
    print(json.dumps(result, indent=2))
