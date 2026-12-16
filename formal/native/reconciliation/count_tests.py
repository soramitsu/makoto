#!/usr/bin/env python3
"""Regression controls for the count-first archive. Read retained code only as data."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import count_verify as audit, room_tests
else:
    import count_verify as audit
    import room_tests

import count_pair
import mixes
import seed_checks

verify, require = audit.verify, audit.require
source, edited = audit.count_run.source, room_tests.edited


def check(root):
    primary, grouped = root / "count-run", root / "grouped-run"
    fixture = mixes.count_fixture(primary)
    body = mixes.check_inputs(primary, fixture)
    verify.inputs(primary, root / "tools", expected_obligations=audit.count_run.TOTAL)
    changes = []

    @contextmanager
    def reject(label, reason):
        try:
            yield
        except ValueError as error:
            require(reason in str(error), f"{label} gave the wrong error {error}")
            changes.append(label)
        else:
            raise ValueError("accepted " + label)

    # Check each position against the LLVM listing, independently of the
    # fixture hash. Also change a decoded register without changing the bytes.
    listing = (root / "count-proof/count-llvm.txt").read_text()
    base, raw = mixes.arm.Image(primary / "measure").symbol(mixes.arm.SYMBOL)
    require(raw == body, "body mismatch")

    def parse(text, data):
        return audit.count_arm.grouped_arm.parse_listing(
            text, base, data, count=audit.count_arm.COUNT, parse=audit.count_arm.operation)

    original = parse(listing, body)
    for pc in range(len(original)):
        changed = bytearray(raw)
        changed[4 * pc] ^= 1
        with reject(f"word {pc}", f"LLVM byte mismatch at {pc}"):
            parse(listing, changed)
    with reject("LLVM operand", "mnemonic"):
        altered = parse(listing.replace("x14, x27, #0x0, hs", "x14, x28, #0x0, hs"), body)
        source.expect("mnemonic", altered, original)

    with TemporaryDirectory(prefix="count-tests-") as tmp:
        work = Path(tmp)
        package = shutil.copytree(primary / "package", work / "package", symlinks=True)
        verify.inventory(package)

        def project():
            with TemporaryDirectory(dir=work) as out:
                return audit.count_run.check_source(package, root / "run", Path(out) / "src", grouped)

        project()
        src = package / "src/reconciliation.mkt"
        prefix, row = src.read_bytes().split(b"fn record_room(", 1)
        for label, old, new in [
            ("kind", b"if k == 1 {", b"if k == 0 {"),
            ("count", b"if n != 0 {", b"if n == 0 {"),
            ("count column", b"let n = count[i];", b"let n = collected[i];"),
            ("borrow", b"if c > s {", b"if c < s {"),
        ]:
            data = prefix + b"fn record_room(" + row.replace(old, new, 1)
            with edited(src, data), reject(label, "changed count source"):
                project()

        artifact = package / "target/release" / source.PACKAGE
        receipt = artifact.with_suffix(".ofuda")
        with edited(artifact, artifact.read_bytes() + b" "), reject("Core", "artifact changed"):
            project()
        with edited(receipt, receipt.read_bytes() + b"\n"), reject("encoding", "noncanonical"):
            project()
        for key, value, reason in [
            ("assumptions", ["extra"], "assumptions"),
            ("summary", {"open": 1}, "proof summary"),
            ("partial", ["extra"], "assumptions"),
            ("intrinsics", ["extra"], "assumptions"),
        ]:
            record = json.loads(receipt.read_bytes())
            record[key] = value
            with edited(receipt, source.canonical(record)), reject(key, reason):
                project()
        for key, value, reason in [
            ("goal", "sha256:" + "0" * 64, "count-first receipt"),
            ("depends_on", ["extra"], "count-first receipt"),
            ("status", "open", "changed"),
            ("axioms", ["extra"], "changed"),
        ]:
            record = json.loads(receipt.read_bytes())
            record["obligations"][0][key] = value
            with edited(receipt, source.canonical(record)), reject(key, reason):
                project()

        # Recompute the immediate manifests. Replaying either trial twice
        # and changing the accepted prefix must still fail.
        paired = shutil.copytree(root / "paired", work / "paired", symlinks=True)
        verify.inventory(paired)
        count_pair.replay(root, paired)
        first, other = (paired / k for k in count_pair.ORDERS)

        @contextmanager
        def rehash(folder, name, data):
            manifest = folder / "manifest.json"
            info = json.loads(manifest.read_bytes())
            info["files"][name] = verify.digest(data)
            updated = (json.dumps(info, indent=2) + "\n").encode()
            with edited(folder / name, data), edited(manifest, updated):
                yield

        with rehash(other, "trials.csv", (first / "trials.csv").read_bytes()), \
                reject("duplicate timings", "repeated trial stream"):
            count_pair.replay(root, paired)
        with edited(first / "grouped.o", (first / "kernel.o").read_bytes()), \
                reject("wrong object", "different compiled objects"):
            count_pair.replay(root, paired)
        seeds = shutil.copytree(root / "seeds", work / "seeds", symlinks=True)
        verify.inventory(seeds)
        seed_checks.replay(primary, fixture, seeds)
        data = (seeds / "snapshots.csv").read_bytes().replace(b",whole,", b",split,", 1)
        with rehash(seeds, "snapshots.csv", data), reject("holdout", "changed holdout snapshots"):
            seed_checks.replay(primary, fixture, seeds)
        for name in audit.PRINTS:
            path = work / (name + ".log")
            text = (root / "count-proof" / path.name).read_text()
            path.write_text(text)
            audit.checked(name, work)
            path.write_text(text.splitlines()[0].split("' ")[0] +
                            "' depends on axioms: [sorryAx]\n" + text.split("\n", 1)[1])
            with reject(name + " dependencies", "unexpected dependencies"):
                audit.checked(name, work)
    require(len(changes) == len(set(changes)), "duplicate control labels")
    return {"rejected": len(changes), "word_changes": len(original),
            "other": changes[len(original):]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().archive), indent=2))

