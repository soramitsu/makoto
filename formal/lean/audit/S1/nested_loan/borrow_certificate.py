#!/usr/bin/env python3
"""Link every released destination in the nested-loan family to its 16 native certificates."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import borrow_chain as chain
import borrow_gate as gate
import borrow_cert_emit as emit
import borrow_cert_observe as obs
import borrow_cert_replay as proof
import borrow_cert_tags as tags


def qualify(bundle, folder):
    mode = argparse.Namespace(bundle=bundle, dispatch=None, kamotsu=None, save=None)
    inputs = chain.collect(None, mode, gate)
    kernel, cases = obs.observations(folder / "observed", bundle, inputs)
    support = proof.closure(inputs)
    extension, names = emit.extension(kernel, cases)
    if set(support) & set(extension):
        raise ValueError("duplicate Lean module")
    return kernel, cases, support, extension, emit.identity_modules(), names + [emit.IDENTITY]


def validate_log(path, sources):
    lines = path.read_text().splitlines()
    if (len(lines) < 2 or lines[-1] != f"Replayed {len(sources)} Lean modules."
            or sorted(lines[:-1]) != sorted("Checking " + n for n in sources)):
        raise ValueError(f"missing, repeated or extra checks in {path.name}")
    done = set()
    for entry in lines[:-1]:
        n = entry.removeprefix("Checking ")
        if any(dep in sources and dep not in done for dep in proof.deps(sources[n])):
            raise ValueError(f"missing or out-of-order dependency of {n}")
        done.add(n)


def vm_output():
    return "".join(f"Index{k} sha256:{key} matched 16 statements, 16 files and five controls.\n"
                   for k, key in enumerate(obs.OFUDA))


def vm(tree, bundle, folder, save):
    args = ["lean", "-j", "1", "-DwarningAsError=true", "-DautoImplicit=false",
            "-s", "131072", "--run", "BorrowCertIdentityCheck.lean",
            bundle, folder / "observed", obs.identity.PRELUDE, chain.HERE / "Definitions.lean.inc",
            *("sha256:" + key for key in obs.OFUDA)]
    actual = subprocess.check_output(args, cwd=tree, text=True,
        env=dict(os.environ, LEAN_PATH=str(tree.resolve()), LEAN_NUM_THREADS="1"))
    if actual != vm_output():
        raise ValueError("unexpected independent Lean digest check output")
    if save:
        obs.write(folder / "identity-vm.log", actual.encode())


def manifest(bundle, folder, kernel, cases, support, extension, digest_modules, names):
    validate_log(folder / "support.log", support)
    validate_log(folder / "certificates.log", extension)
    validate_log(folder / "digests.log", digest_modules)
    if (folder / "identity-vm.log").read_text() != vm_output():
        raise ValueError("incomplete Lean VM checks")
    if not (folder / "version.log").read_text().startswith("Lean (version 4.30.0,"):
        raise ValueError("expected Lean 4.30.0")
    table = []
    totals = Counter()
    for k, case in cases.items():
        records = []
        root = bundle / f"s1/nested-indices/Index{k}"
        for i, row in enumerate(case["rows"], 1):
            g = row["goal"]
            cert = row["cert"]
            ms = row["matrices"]
            calls = row["calls"]
            category = ("field-slice" if cert.get("prepared") else
                        "direct-simplified" if i in obs.DIRECT and i not in obs.SHAPES else
                        cert["translation"])
            totals[category] += 1
            totals["files"] += 1
            totals["branches"] += len(ms)
            totals["rows"] += sum(len(m) for m in ms)
            totals["active_rows"] += sum(len(c["weights"]) for c in calls)
            records.append({"position": i, "id": g["id"], "profile": cert["profile"],
                            "goal": g["digest"], "selector": cert["translation"],
                            "evidence": obs.tagged("evidence", row["data"]),
                            "bytes": len(row["data"]), "kernel_calls": len(calls),
                            "rows": [len(m) for m in ms], "columns": len(ms[0][0]),
                            "signed": sha256(obs.canonical(ms)).hexdigest(),
                            "host": sha256(obs.canonical(calls)).hexdigest()})
        table.append({"index": k, "source": obs.sha(root.with_suffix(".mkt")),
                      "core": obs.tagged("core", case["raw"]),
                      "inventory": obs.sha(root.with_suffix(".inventory.json")),
                      "ofuda": "sha256:" + obs.OFUDA[k], "base": case["base"], "receipts": records})
    files = {str(p.relative_to(folder)): obs.sha(p) for p in sorted(folder.rglob("*"))
             if p.is_file() and p != folder / "report.json"}
    return {"tools": obs.read(folder / "observed/tools.json"),
            "kernel": obs.tagged("core", obs.canonical(kernel)),
            "modules": {proof.file(n): proof.digest(body) for n, body in (support | extension | digest_modules).items()},
            "conclusions": names, "totals": dict(totals), "indices": table, "files": files}


def rebuild(tree, bundle, folder, support, extension, digest_modules, jobs, save=None):
    version = subprocess.check_output(["lean", "--version"])
    if not version.startswith(b"Lean (version 4.30.0,"):
        raise ValueError("wrong Lean toolchain")
    if save:
        obs.write(save / "version.log", version)
    for label, sources in (("support", support), ("certificates", extension), ("digests", digest_modules)):
        if save:
            print(f"Replaying {len(sources)} {label} modules", flush=True)
            with (save / (label + ".log")).open("x") as log, redirect_stdout(log):
                proof.check(tree, sources, jobs)
        else:
            proof.check(tree, sources, jobs)
    vm(tree, bundle, folder, save)
    for name, body in (support | extension | digest_modules).items():
        if (tree / proof.file(name)).read_bytes() != body.encode():
            raise ValueError(f"changed Lean source {name}")


def run(args):
    bundle = args.bundle.resolve(strict=True)
    folder = args.save.resolve() if args.save else bundle / "certificate"
    if args.save:
        if not args.kamotsu or not args.harness:
            raise ValueError("--save needs both frozen executables")
        tool, harness = (p.resolve(strict=True) for p in (args.kamotsu, args.harness))
        if obs.sha(tool) != obs.archive.COMPILER or obs.sha(harness) != obs.HARNESS:
            raise ValueError("this rehearsal requires the two matching archived binaries")
        folder.mkdir()
        with TemporaryDirectory(prefix="makoto-issue-") as work:
            obs.collect(Path(work), folder / "observed", bundle, tool, harness)
    result = qualify(bundle, folder)
    _, cases, support, extension, digest_modules, names = result
    tag_folder = args.save_tags.resolve() if args.save_tags else bundle / "certificate-tags"
    tagged = args.save_tags or (not args.save and tag_folder.exists())
    if tagged:
        tag_sources, tag_names = tags.generate(cases)
    checked = args.save or args.save_tags or args.replay
    if checked:
        with TemporaryDirectory(prefix="makoto-issue-lean-") as work:
            rebuild(Path(work), bundle, folder, support, extension, digest_modules,
                    args.jobs, folder if args.save else None)
            if tagged:
                tags.check(Path(work), tag_sources, args.jobs, tag_folder if args.save_tags else None)
    expected = manifest(bundle, folder, *result)
    raw = (json.dumps(expected, sort_keys=True, indent=2) + "\n").encode()
    if args.save:
        obs.write(folder / "report.json", raw)
    elif (folder / "report.json").read_bytes() != raw:
        raise ValueError("certificate evidence or Lean source and audit list differ from the manifest")
    totals = expected["totals"]
    mode = "Replayed" if checked else "Matched archived"
    print(f"{mode} {len(support)+len(extension)+len(digest_modules)} Lean modules and {len(names)} audited conclusions.")
    print(f"Matched {len(cases)} native releases, {totals['files']} certificates, "
          f"{totals['branches']} kernel calls and {totals['rows']} signed rows.")
    if tagged:
        tags.validate(tag_folder, expected, tag_sources, tag_names, validate_log, bool(args.save_tags))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True,
                        help="published nested-loan evidence directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", action="store_true", help="rerun Lean and leanchecker from source")
    mode.add_argument("--save", type=Path, help="qualify new releases and proofs in a new directory")
    parser.add_argument("--save-tags", type=Path,
                        help="replay all modules and record the separate tagged evidence proofs")
    parser.add_argument("--kamotsu", type=Path)
    parser.add_argument("--harness", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    if (args.kamotsu or args.harness) and not args.save:
        parser.error("--kamotsu and --harness apply only to --save")
    run(args)


if __name__ == "__main__":
    main()
