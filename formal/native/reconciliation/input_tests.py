#!/usr/bin/env python3
"""Check the four batch input archives on disposable copies, without invoking tools."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import struct
from tempfile import TemporaryDirectory
from unittest.mock import patch

if __package__:
    from . import archive_tests, carry_run, compare_batches, room_run, room_tests, source, verify
else:
    import archive_tests
    import carry_run
    import compare_batches
    import room_run
    import room_tests
    import source
    import verify

import mixes


@contextmanager
def reindexed(run, path, changed):
    """Make both the file and the manifest agree on the changed bytes."""
    manifest = run / "manifest.json"
    info = json.loads(manifest.read_bytes())
    info["files"][path.relative_to(run).as_posix()] = verify.digest(changed)
    updated = (json.dumps(info, indent=2, sort_keys=True) + "\n").encode()
    with room_tests.edited(path, changed), room_tests.edited(manifest, updated):
        yield


def other_uuid(data):
    # Simulate the linker's metadata variation while preserving all sections.
    raw = bytearray(data)
    pos = 32
    for _ in range(struct.unpack_from("<I", raw, 16)[0]):
        code, size = struct.unpack_from("<II", raw, pos)
        if code == 0x1B and size == 24:  # LC_UUID
            raw[pos + 8] ^= 1
            return bytes(raw)
        pos += size
    raise ValueError("missing Mach-O UUID")


def check(base, carry, payment, archive, tools):
    rejected = []

    def reject(name, reason, fn, *args):
        archive_tests.reject(reason, fn, *args)
        rejected.append(name)

    with TemporaryDirectory(prefix="batch-inputs-") as tmp:
        work = Path(tmp)
        # Exercise the real snapshot and projection stages. Skip certificate
        # replay and the external build in this input-only test.
        def linked_digest(root, info, directory):
            return {"function_sha256": verify.digest(verify.arm.linked(root / "measure"))}

        stage = work / "stage"
        with patch.object(verify, "replay", return_value={}), \
                patch.object(verify, "rebuild", side_effect=linked_digest), \
                patch.object(room_run, "check_source", wraps=room_run.check_source) as projection:
            report = room_run.check(archive, base, payment, tools, stage)
        original, current, previous = (stage / k for k in ("base", "archive", "payment"))
        projection.assert_called_once_with(current / "package", original, stage / "expected", previous)
        source.expect("payment snapshot", report["payment_manifest_sha256"],
                      mixes.digest(previous / "manifest.json"))
        variant = shutil.copytree(carry, work / "carry", symlinks=True)
        verify.inputs(variant, tools, expected_obligations=carry_run.TOTAL)
        carry_run.check_source(variant / "package", original, work / "expected")
        body = mixes.check_inputs(variant, mixes.carry_fixture(variant))

        def check_capacity():
            verify.inputs(current, tools, expected_obligations=room_run.TOTAL)

        release = Path("package/target/release") / source.PACKAGE
        receipt = release.with_suffix(".ofuda")
        blob = next((current / release.with_suffix(".evidence")).iterdir())
        with reindexed(current, blob, blob.read_bytes() + b" "):
            reject("reindexed evidence", "evidence digest mismatch", check_capacity)
        changed = json.loads((current / receipt).read_bytes())
        first, second = changed["obligations"][:2]
        first["evidence"] = second["evidence"]
        with reindexed(current, current / receipt, source.canonical(changed)):
            reject("reassigned evidence", "evidence inventory mismatch", check_capacity)

        before, after = [json.loads((run / receipt).read_bytes()) for run in (original, variant)]
        before["obligations"].reverse()
        reject("baseline order", "baseline receipt", carry_run.compare_goals, before, after)
        before["obligations"].reverse()
        old = {p["id"] for p in before["obligations"]}
        added = next(p for p in after["obligations"] if p["id"] not in old)
        added["goal"] = "sha256:" + "0" * 64
        reject("new carry goal", "carry receipt", carry_run.compare_goals, before, after)

        image = (variant / "measure").read_bytes()
        verify.require(image.count(body) == 1, "ambiguous carry batch")
        for name, data, reason in [
            ("kernel.c", (variant / "kernel.c").read_bytes() + b" ", "input kernel.c"),
            ("kernel.o", (variant / "kernel.o").read_bytes() + b" ", "input kernel.o"),
            ("measure", image.replace(body, bytes([body[0] ^ 1]) + body[1:]), "baseline body changed"),
        ]:
            with reindexed(variant, variant / name, data):
                reject("carry " + name, reason, compare_batches.join, original, variant, work)

        for run, fixture in [(original, mixes.rebuilt_fixture), (variant, mixes.carry_fixture)]:
            path = run / "measure"
            expected = mixes.check_inputs(run, fixture(run))
            with reindexed(run, path, other_uuid(path.read_bytes())):
                verify.require(mixes.check_inputs(run, fixture(run)) == expected, "relink changed body")
    return {"archives": 4, "uuid_changes_accepted": 2, "rejected": rejected, "count": len(rejected)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("base", "carry", "payment", "archive", "tools"):
        parser.add_argument("--" + name, required=True, type=Path)
    print(json.dumps(check(**vars(parser.parse_args())), sort_keys=True))
