#!/usr/bin/env python3
"""Check rejection of altered generator evidence on disposable copies.

The archive is data only. The controls exercise the internal readers
directly, without relying on the outer archive fingerprint.
"""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import capture_archive, room_tests, seed_archive, seed_image, seed_probe, seed_verify as audit
else:
    import capture_archive
    import room_tests
    import seed_archive
    import seed_image
    import seed_probe
    import seed_verify as audit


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
    "SeedLoop": ("state propagation", "finalSeed n (Retail.receipt x).2", "finalSeed n x"),
    "SeedDriver": ("short run", "walk 1000000", "walk 999999"),
}


def check(root):
    previous, out = root / "capture", root / "proof"
    run = audit.run_path(previous)
    modules, machine = audit.generate(previous)
    audit.require(modules.keys() == SOURCE_EDITS.keys(), "generator source mutation coverage")
    seed_archive.proof(previous, out)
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
            return audit.report(previous, tree, modules, machine)

        record = tree / "seed-report.json"
        baseline = report()
        capture_archive.compare(record, baseline)
        for name, (label, old, new) in SOURCE_EDITS.items():
            path = tree / (name + ".lean")
            changed = modules[name].replace(old.encode(), new.encode(), 1)
            with room_tests.edited(path, changed), reject(label, "changed generator source " + name):
                report()

        log = tree / "SeedArithmetic.log"
        lines = log.read_bytes().splitlines(keepends=True)
        for label, edited, reason in (
            ("unapproved axiom", log.read_bytes().replace(b"propext", b"sorryAx", 1), "unexpected dependencies"),
            ("reordered dependencies", b"".join(reversed(lines)), "unexpected dependencies"),
            ("missing dependency", b"".join(lines[:-1]), "SeedArithmetic output count"),
        ):
            with room_tests.edited(log, edited), reject(label, reason):
                report()

        with room_tests.edited(tree / "CaptureRetail.olean", b""), reject("parent object", "changed capture rebuild"):
            report()
        obj = tree / "SeedImage.olean"
        changed = bytearray(obj.read_bytes())
        changed[-1] ^= 1
        with room_tests.edited(obj, changed), reject("object byte", "changed data in seed-report.json"):
            capture_archive.compare(record, report())
        with room_tests.edited(record, record.read_bytes() + b" "), reject("report bytes", "changed data"):
            capture_archive.compare(record, baseline)

        # The module set itself is checked before missing files are opened.
        (tree / "extra.log").touch()
        with reject("extra file", "proof inventory"):
            seed_archive.proof(previous, tree)
        (tree / "extra.log").unlink()
        obj.unlink()
        with reject("missing object", "proof inventory"):
            seed_archive.proof(previous, tree)
        obj.symlink_to((out / obj.name).resolve())
        with reject("indirect object", "archive contains a symlink"):
            seed_archive.proof(previous, tree)

    path = root / "probe.json"
    raw = path.read_bytes()
    probe = json.loads(raw)
    capture_archive.compare(path, probe)
    return {"reader_changes": tested, "image_changes": seed_image.controls(run),
            "probe_changes": seed_probe.controls(run, probe)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="extracted delta-seeded qualification")
    print(json.dumps(check(parser.parse_args().archive), indent=2, sort_keys=True))
