"""Prove every released Windows rules v2 question and record generator coverage.

This is a supplemental direct proof audit. It never turns a generator refusal
into a match, changes the general checker's verdict, or promotes a package.
"""
import argparse
import json
from pathlib import Path

import crypto_released
import echo_released
import echo_stats
import files_released
import gate
import real_goals as real
import released_claims as released
import tls_released
import windows_values


def account(rows, compared, proofs, *, complete=False):
    """Join by obligation ID within the package. Counts alone can hide a missing proof."""
    order = [r["id"] for r in rows]
    matched = compared["matched_ids"] + compared["declaration_ids"]
    for observed in (order, matched, proofs):
        real.require(len(observed) == len(set(observed)), "repeated obligation")
    real.require(set(matched) | set(proofs) == set(order), "missing or extraneous obligation")
    direct = set(proofs)
    if complete:
        real.require(direct == set(order), "missing direct proof")
    general = set(matched)
    return [{"id": r["id"], "goal": r["goal"], "general": r["id"] in general,
             "direct": r["id"] in direct} for r in rows]


def comparison_mode(report, name, compared):
    """Retain the supplying comparison's mode only for the same observed rows."""
    if report is None or "host_questions" not in report:
        return None
    mode = report["host_questions"]
    real.require(type(mode) is bool and report.get("declarations") is True,
                 "invalid comparison mode")
    supplied = report["packages"][name]
    for field in ("core", "matched_ids", "declaration_ids", "refused", "accepted"):
        real.require(supplied[field] == compared[field], f"{name}: stale comparison {field}")
    return mode


def audit(args):
    source = args.inputs.resolve().parent / "report.json"
    report = real.read(source) if source.is_file() else None
    mode = None
    inventory = {}
    compiler = None
    total = gaps = direct = 0
    for name in real.SERVICES:
        folder = args.work.resolve() / name
        folder.mkdir()
        for ext in (".json", ".ukehi", ".statements"):
            src = args.work.resolve() / (name + ext)
            (folder / src.name).write_bytes(src.read_bytes())
        run = argparse.Namespace(**vars(args))
        run.work = folder
        run.inputs = folder
        run.gate = args.reviewed / "gate.zip"
        data = released.packet(run, name)
        raw, observed, _, doc = data
        build = (doc["codegen"]["target"], doc["toolchain"]["build"])
        real.require(compiler in (None, build), "mixed targets or compiler builds")
        compiler = build
        original = real.read(args.inputs / (name + ".json.lean-observation"))
        comparison = real.compare(name, raw, observed, original, declarations=True)
        mode = comparison_mode(report, name, comparison)
        if name in ("gate", "files"):
            legacy = argparse.Namespace(**vars(run))
            legacy.work = folder / "proof"
        if name == "gate":
            ids = gate.check(legacy)
        elif name == "files":
            ids = files_released.check(legacy)
        elif name == "echo":
            ids = echo_stats.check(run) + echo_released.check(run)
        elif name == "crypto":
            ids = crypto_released.check(run)
        else:
            real.require(name == "tls", "unhandled service")
            ids = tls_released.check(run)
        if name in ("gate", "echo"):
            ids += windows_values.check(run, name, ids)
        real.require(data == released.packet(run, name), "changed release packet")
        rows = account(observed["goals"], comparison, ids, complete=True)
        missing = sum(not r["general"] for r in rows)
        total += len(rows)
        gaps += missing
        direct += len(ids)
        inventory[name] = dict(core=doc["core"], base=doc["base"], questions=rows,
                               refused=comparison["refused"], accepted=comparison["accepted"])
        print(f"{name} covered {missing} generator omissions in {len(ids)} direct proofs.", flush=True)
    output = dict(compiler=compiler, host_questions=mode, packages=inventory)
    (args.work / "coverage.json").write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    label = {True: "Host", False: "Ordinary", None: "Supplied"}[mode]
    print(f"{label} comparison {total-gaps}/{total}. Direct proofs {direct}/{total}, "
          f"covering {gaps} generator omissions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="windows-release --declarations inputs")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archives")
    parser.add_argument("--provider", type=Path, required=True, help="Windows provider archives")
    parser.add_argument("--checked", type=Path, required=True, help="trusted data_package.py proof directory")
    args = parser.parse_args()
    released.produce(args, real.SERVICES)
    audit(args)


if __name__ == "__main__":
    main()
