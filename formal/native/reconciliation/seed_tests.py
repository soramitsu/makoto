#!/usr/bin/env python3
"""Check rejection of altered generator evidence on disposable copies.

The archive is data only. The controls exercise the internal readers
directly, without relying on the outer archive fingerprint. With
--rebuilt and --lean-bin, also check targeted mutations in local Lean.
"""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import lifetime_archive, room_tests, seed_image, seed_probe, projection_verify as audit
else:
    import lifetime_archive
    import room_tests
    import seed_image
    import seed_probe
    import projection_verify as audit


# One semantic change in each of the generator's regenerated Lean sources.
SOURCE_EDITS = {
    "SeedArithmetic": ("rotated threshold", "0x1999999999999999", "0x1999999999999998"),
    "SeedRemainder": ("high multiply", "k.toNat / 2^64", "k.toNat / 2^63"),
    "SeedMachine": ("stack register", "if n = 31", "if n = 30"),
    "SeedAssembler": ("logical immediate", "rotation <<< 16", "rotation <<< 17"),
    "SeedProgram": ("initial seed", "0xcdef", "0xcdee"),
    "SeedImage": ("embedded word", "0xaa0003f6", "0xaa0003f7"),
    "SeedMemory": ("padding overwrite", "p.toNat + 154", "p.toNat + 155"),
    "SeedStores": ("hash offset", "8*(i-122)", "8*(i-121)"),
    "SeedInvariant": ("scale factor", "0x2545f4914f6cdd1d", "0x2545f4914f6cdd1c"),
    "SeedDraws": ("payment quantity", "high v (s.x 0) >>> 1", "high v (s.x 0) >>> 2"),
    "SeedPaths": ("maintenance fork", "(a s).1 % 5", "(a s).1 % 3"),
    "SeedFields": ("unused payload", "s.x 24, s.x 25", "s.x 25, s.x 24"),
    "SeedPass": ("waiver test", "(c s).1 % 10", "(c s).1 % 5"),
    "SeedLoop": ("state propagation", "iterateState next n (next x)", "iterateState next n x"),
    "SeedDriver": ("short run", "walk 1000000", "walk 999999"),
    "SeedIsolation": ("zeroed payload", "some (i.state.stk 176)", "some 0"),
}


# Require the intended semantic failure at the named theorem. A parser
# error, missing import, timeout or recursion limit must fail the control.
PROOF_EDITS = (
    ("SeedImage", "assembledEq", "is false", *SOURCE_EDITS["SeedImage"]),
    ("SeedLoop", "succSeed", "unsolved goals", *SOURCE_EDITS["SeedLoop"]),
    ("SeedDriver", "rejects", "Type mismatch", "unchecked literals",
     "if Image.accepts code data then", "if Image.accepts code data || code == Image.words then"),
    ("SeedIsolation", "retained", "unsolved goals", *SOURCE_EDITS["SeedIsolation"]),
)


def proof_controls(root, rebuilt, lean_bin):
    """Import only the trusted local rebuild, including the generated SeedImage."""
    lifetime_archive.caller.compare_proofs(root / "proof", rebuilt)
    env = dict(os.environ, LEAN_PATH=str(rebuilt.resolve()))
    lean = lean_bin.resolve() / "lean"
    rejected = []
    with TemporaryDirectory(prefix="seed-lean-") as tmp:
        for name, theorem, reason, label, old, new in PROOF_EDITS:
            edited = Path(tmp) / (name + ".lean")
            source = (rebuilt / edited.name).read_text()
            # Stop after the theorem so downstream errors cannot mask the cause.
            start = source.index("theorem " + theorem + " ")
            prefix = source[:source.index("\n\n", start)]
            audit.require(old in prefix, "missing edit for " + theorem)
            first, last = source.count("\n", 0, start) + 1, len(prefix.splitlines())
            ns = "NiuePay." + audit.PLAN["seed"]["modules"][name][0]
            edited.write_text(prefix.replace(old, new, 1) + f"\n#print axioms {theorem}\nend {ns}\n")
            result = subprocess.run(
                [lean, "-j1", "-s65536", "-DautoImplicit=false", "-DwarningAsError=true", "--json", edited.name],
                cwd=tmp, env=env, text=True, capture_output=True)
            messages = [json.loads(line) for line in result.stdout.splitlines()]
            errors = [m for m in messages if m["severity"] == "error"]
            failed = any(f"{ns}.{theorem}' depends on axioms:" in m["data"] and "sorryAx" in m["data"]
                         for m in messages if m["severity"] == "information")
            audit.require(result.returncode == 1 and failed and len(errors) == 1
                          and errors[0]["fileName"] == edited.name
                          and first <= errors[0]["pos"]["line"] <= last and reason in errors[0]["data"],
                          f"expected {label} to fail {ns}.{theorem}: {(result.stderr + result.stdout)[:600]}")
            rejected.append(label)
    return rejected


def check(root):
    previous, out = root / "capture", root / "proof"
    run = audit.seed_path(previous)
    modules, machine = audit.generate("seed", None, previous)
    audit.require(modules.keys() == SOURCE_EDITS.keys(), "generator source mutation coverage")

    def extension(folder):
        return lifetime_archive.extension("seed", previous, folder,
                                          lifetime_archive.ARCHIVES["capture"]["combined"])

    extension(out)
    tested = []

    @contextmanager
    def reject(label, reason):
        try:
            yield
        except ValueError as error:
            audit.require(reason in str(error), f"{label} rejected for a different reason: {error}")
            tested.append(label)
        else:
            raise ValueError("accepted " + label)

    with TemporaryDirectory(prefix="seed-tests-") as temp:
        tree = shutil.copytree(out, Path(temp) / "proof")

        def report():
            return audit.report(previous, tree, modules, machine, stage="seed")

        record = tree / "seed-report.json"
        baseline = report()
        lifetime_archive.compare(record, baseline)
        for name, (label, old, new) in SOURCE_EDITS.items():
            path = tree / (name + ".lean")
            changed = modules[name].replace(old.encode(), new.encode(), 1)
            with room_tests.edited(path, changed), reject(label, "seed report: invalid proof extension"):
                report()

        log = tree / "SeedArithmetic.log"
        lines = log.read_bytes().splitlines(keepends=True)
        for label, edited, reason in (
            ("unapproved axiom", log.read_bytes().replace(b"propext", b"sorryAx", 1), "seed report: invalid proof extension"),
            ("reordered dependencies", b"".join(reversed(lines)), "seed report: invalid proof extension"),
            ("missing dependency", b"".join(lines[:-1]), "seed report: invalid proof extension"),
        ):
            with room_tests.edited(log, edited), reject(label, reason):
                report()

        with room_tests.edited(tree / "CaptureRetail.olean", b""), reject("parent object", "seed report: invalid proof extension"):
            report()
        obj = tree / "SeedImage.olean"
        changed = bytearray(obj.read_bytes())
        changed[-1] ^= 1
        with room_tests.edited(obj, changed), reject("object byte", "changed data in seed-report.json"):
            lifetime_archive.compare(record, report())
        with room_tests.edited(record, record.read_bytes() + b" "), reject("report bytes", "changed data"):
            lifetime_archive.compare(record, baseline)

        # The module set itself is checked before missing files are opened.
        (tree / "extra.log").touch()
        with reject("extra file", "proof inventory"):
            extension(tree)
        (tree / "extra.log").unlink()
        obj.unlink()
        with reject("missing object", "proof inventory"):
            extension(tree)
        obj.symlink_to((out / obj.name).resolve())
        with reject("indirect object", "archive contains a symlink"):
            extension(tree)

    path = root / "probe.json"
    raw = path.read_bytes()
    probe = json.loads(raw)
    lifetime_archive.compare(path, probe)
    return {"reader_changes": tested, "image_changes": seed_image.controls(run),
            "probe_changes": seed_probe.controls(run, probe)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="extracted delta-seeded qualification")
    parser.add_argument("--rebuilt", type=Path, help="trusted local build from projection_verify.py --stage seed")
    parser.add_argument("--lean-bin", type=Path, help="also check the source edits through local Lean")
    args = parser.parse_args()
    if bool(args.rebuilt) != bool(args.lean_bin):
        parser.error("pass --rebuilt and --lean-bin together")
    result = check(args.archive)
    if args.rebuilt:
        result["lean_changes"] = proof_controls(args.archive, args.rebuilt, args.lean_bin)
    print(json.dumps(result, indent=2, sort_keys=True))
