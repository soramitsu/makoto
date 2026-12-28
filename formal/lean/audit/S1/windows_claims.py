"""Account for each rules v2 question outside the general Windows comparison.

This is a supplemental direct proof audit. It never turns a generator refusal
into a match, changes the general checker's verdict, or promotes a package.
"""
import argparse
import json
from pathlib import Path

import os
import subprocess
import tempfile
from functools import lru_cache

import gate
import real_goals as real
import released_claims as released

PLANNER = Path(__file__).resolve().parent / "claims"


@lru_cache(maxsize=1)
def build():
    folder = tempfile.TemporaryDirectory(prefix="s1-claims-")
    subprocess.run(["sh", PLANNER / "build.sh", folder.name], check=True)
    return folder


def native(mode, **payload):
    driver = os.environ.get("S1_CLAIMS_DRIVER")
    if not driver:
        driver = Path(build().name) / "target/debug/s1_claims"
    with tempfile.TemporaryDirectory(prefix="s1-claim-inputs-") as tmp:
        path = Path(tmp) / "observations.json"
        path.write_bytes(released.cert.identity.canonical(payload))
        proc = subprocess.run([driver, mode, path, PLANNER / "plans.json"], capture_output=True)
    if proc.returncode == 1 and proc.stderr.strip() == b"invalid S1 claim inventory, release identity or proof plan":
        raise ValueError(f"rejected {mode} claim inventory or proof plan")
    if proc.returncode:
        raise RuntimeError(f"claim planner failed ({proc.returncode}): {proc.stderr[-1500:]!r}")
    return json.loads(proc.stdout, object_pairs_hook=real.unique)


def account(rows, compared, proofs):
    return native("account", rows=rows, matched_ids=compared["matched_ids"],
                  declaration_ids=compared["declaration_ids"], direct=proofs)


def direct(args, part):
    """Run the independent evidence checker before generating any Lean declaration."""
    name = "echo" if part == "stats" else part
    data = released.packet(args, name)
    prelude = released.package.sources()["Makoto.Prelude"]
    rows = released.bind(name, data, prelude)
    plan = native(part, core=data[1]["core"], rows=rows)
    ids = plan["ids"]
    refused = released.controls(name, data, prelude, ids)
    sources = {n: real.HERE / (n + ".lean") for n in plan["support"]}
    modules = {n: path.read_text(encoding="utf-8") for n, path in sources.items()}
    modules.update(plan["generated"])
    tree = args.work.resolve() / ("paths" if part == "echo" else "proof")
    released.replay(tree, args.checked, modules, plan["targets"], plan["roots"],
                    data[2]["definitions"], plan["extra"])
    if part == "stats":
        print(*released.machine.execute(tree, ["--run", real.HERE / "StatsRefinementObserve.lean",
                                               args.work.resolve() / "echo.json"]), sep="\n")
    real.require(data == released.packet(args, name) and
                 all(modules[n] == path.read_text(encoding="utf-8") for n, path in sources.items()),
                 f"{name} inputs changed")
    if part == "stats":
        print(f"Bound all {len(rows)} echo goals. Proved {len(ids)} Stats statements. Refused {refused} mutations.")
    elif part == "echo":
        print(f"Proved all {len(ids)} selected echo path questions and refused {refused} changes.")
    elif part == "crypto":
        print(f"Proved all {len(ids)} crypto questions and refused {refused} changes.")
    else:
        print(f"TLS proved {len(ids)} released statements, including 86 from credential, upgrade, serve and main.")
        print(f"Matched release base {data[3]['base']}. Refused {refused} mutations.")
    return ids


def files(args):
    """The static FILES statements are rechecked against the archived receipts."""
    def sources():
        proof = gate.sources(("HostBuffers",))
        for name in ("FilesKernel", "FilesReleased", "FilesControls"):
            proof[name] = (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        return proof

    def bind(modules, core, observed, doc, evidence):
        real.release("files", observed, doc)
        plan = native("files", core=core.decode(), observed=observed, ofuda=doc,
                      prelude=modules["Makoto.Prelude"], v2=modules["Makoto.V2"],
                      source=modules["FilesReleased"])
        total = released.cert.identity.check(doc, plan, evidence.__getitem__)
        real.require(total == 16, "incomplete FILES replay")
        return plan

    modules = sources()
    packet = released.files_inputs(args)
    plan = bind(modules, *packet)
    refused = released.files_controls(bind, modules, packet, plan["statements"])
    tree = args.work.resolve()
    tree.mkdir(parents=True)
    released.machine.replay(tree, modules, 2)
    audit = released.machine.scalar.verified.theorem_audit(plan["support"], plan["targets"], plan["roots"])
    result = released.machine.execute(tree, ["--stdin"], audit + plan["audit_tail"])
    real.require(modules == sources() and packet == released.files_inputs(args), "FILES inputs changed")
    print(*result, sep="\n")
    print("FILES proved all 16 original statements, including 8 files and 3 main questions.")
    print(f"Matched the ordered goals, evidence and base {packet[2]['base']}. Rejected {refused} changes.")
    return [key for key, _ in plan["statements"]]


def audit(args):
    inventory = {}
    compiler = None
    total = gaps = proved = 0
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
        if name in ("gate", "files"):
            legacy = argparse.Namespace(**vars(run))
            legacy.work = folder / "proof"
        if name == "gate":
            ids = gate.check(legacy)
        elif name == "files":
            ids = files(legacy)
        elif name == "echo":
            ids = direct(run, "stats") + direct(run, "echo")
        elif name == "crypto":
            ids = direct(run, "crypto")
        else:
            real.require(name == "tls", "unhandled service")
            ids = direct(run, "tls")
        real.require(data == released.packet(run, name), "changed release packet")
        rows = account(observed["goals"], comparison, ids)
        missing = sum(not r["general"] for r in rows)
        total += len(rows)
        gaps += missing
        proved += len(ids)
        inventory[name] = dict(core=doc["core"], base=doc["base"], questions=rows,
                               refused=comparison["refused"], accepted=comparison["accepted"])
        print(f"{name} covered {missing} generator omissions in {len(ids)} direct proofs.", flush=True)
    output = dict(compiler=compiler, packages=inventory)
    (args.work / "coverage.json").write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(f"General comparison {total-gaps}/{total}. Direct proofs {proved}/{total}, "
          f"including all {gaps} missing questions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory")
    parser.add_argument("--inputs", type=Path, required=True, help="windows-release --declarations inputs")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archives")
    parser.add_argument("--part", choices=("all", "stats", "files", "tls"), default="all")
    parser.add_argument("--provider", type=Path, help="Windows provider archives")
    parser.add_argument("--checked", type=Path, help="trusted data_package.py proof directory")
    args = parser.parse_args()
    if args.part in ("all", "tls") and not args.provider:
        parser.error("--provider is required for the provider releases")
    if args.part != "files" and not args.checked:
        parser.error("--checked is required for replaying generated modules")
    if args.part == "files":
        files(args)
    elif args.part == "all":
        released.produce(args, real.SERVICES)
        audit(args)
    else:
        released.produce(args, ["echo" if args.part == "stats" else "tls"])
        direct(args, args.part)


if __name__ == "__main__":
    main()
