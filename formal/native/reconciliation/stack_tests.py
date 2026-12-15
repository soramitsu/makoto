#!/usr/bin/env python3
"""Exercise the stack proof and timing readers with edits to disposable copies."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import room_tests, stack_archive as archive, stack_timing_tests
else:
    import room_tests
    import stack_archive as archive
    import stack_timing_tests

stack, require = archive.stack, archive.require


def check(root):
    previous, out = root / "caller", root / "proof"
    linked = archive.proof(previous, out)
    modules = stack.sources()
    tested = []

    @contextmanager
    def rejects(label, reason):
        try:
            yield
        except ValueError as error:
            require(reason in str(error), f"{label} gave the wrong error {error}")
            tested.append(label)
        else:
            raise ValueError("accepted " + label)

    with TemporaryDirectory(prefix="stack-tests-") as temp:
        work = Path(temp)
        raw, ops = stack.arm.deferred_code.listing(previous / "arm/validation/delta-run/measure",
                                                    work, saved=out / "deferred-llvm.txt")
        inventory = stack.inventory(raw, ops)
        # Mutate machine fields and the reference operand independently.
        for label, pc, bit in (("allocation", 0, 10), ("pair displacement", 6, 15),
                               ("second register", 6, 10), ("argument base", 31, 5),
                               ("restore", 346, 0), ("release", 352, 10)):
            changed = bytearray(raw)
            changed[4 * pc + bit // 8] ^= 1 << (bit % 8)
            with rejects(label, "SP operands at " + str(pc)):
                stack.inventory(changed, ops)
        wrong = list(ops)
        wrong[6] = ".stp 29 19 31 128"
        with rejects("reference operand", "SP operands at 6"):
            stack.inventory(raw, wrong)
        with rejects("missing word", "ARM64 extent"):
            stack.inventory(raw[:-4], ops)
        require(linked["changed_bits"] == inventory["changed_bits"] == 1120, "wrong SP coverage")

        copy = shutil.copytree(out, work / "proof")
        archive.prior.compare_proofs(out, copy)
        for label, name, old, new in (
            ("address", "SpillMemory", "e.call.sp - 144", "e.call.sp - 136"),
            ("save LR", "SpillStep", ".stp 29 30 31 128", ".stp 29 19 31 128"),
            ("record", "SpillInstruction", "Stores.emit m x n s noise op", "m"),
            ("suffix", "SpillSuffix", "352 ≤ pc", "353 ≤ pc"),
            ("slot", "SpillRun", "some (y pair.2)", "some (y pair.1)"),
            ("row memory", "SpillBatch", "Bytes.fetch next", "Bytes.fetch m"),
            ("adapter", "SpillAdapter", "152 < 160", "144 < 160"),
            ("bank", "SpillHandoff", "z p.2", "z p.1"),
            ("counter", "SpillLive", "else 65535", "else 0"),
            ("continuity", "SpillSend", "Live.retained y z = true", "True"),
            ("image", "SpillImage", "List.replicate 16", "List.replicate 15"),
        ):
            path = copy / (name + ".lean")
            text = path.read_text()
            with room_tests.edited(path, text.replace(old, new, 1).encode()), rejects(label, "changed stack source"):
                stack.report(previous, copy, modules)
        log = copy / "SpillImage.log"
        with room_tests.edited(log, log.read_bytes().replace(b"propext", b"sorryAx", 1)), \
                rejects("axiom", "unexpected dependencies"):
            stack.report(previous, copy, modules)
        parent = copy / "DeferredPreserve.olean"
        with room_tests.edited(parent, b""), rejects("parent object", "changed caller proof"):
            stack.report(previous, copy, modules)
        obj = copy / "SpillRun.olean"
        with room_tests.edited(obj, b""), rejects("object", "changed data"):
            archive.proof(previous, copy)
        with room_tests.edited(obj, b""), rejects("rebuild", "different proof rebuild"):
            archive.prior.compare_proofs(out, copy)
        (copy / "unknown.log").write_bytes(b"")
        with rejects("inventory", "stack proof inventory"):
            archive.proof(previous, copy)

    return {"reader_changes": tested, "changed_bits": linked["changed_bits"],
            "timing_changes": stack_timing_tests.check(previous, root / "full")}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().archive), indent=2))
