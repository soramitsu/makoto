#!/usr/bin/env python3
"""Check the linked proof and timing readers against modified data offline."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import deferred_archive as archive, room_tests
else:
    import deferred_archive as archive
    import room_tests

audit, timing = archive.deferred_verify, archive.deferred_timing
code, require = audit.deferred_code, audit.require


def check(root):
    previous, proof = root / "validation", root / "proof"
    image = previous / "delta-run/measure"
    base, raw = code.arm.Image(image).symbol(code.arm.SYMBOL)
    saved = proof / "deferred-llvm.txt"
    text = saved.read_text()
    modules, machine, _ = audit.generate(previous, saved=saved)
    typed = json.loads((proof / "report.json").read_bytes())
    archive.compare(proof / "deferred-report.json", audit.report(proof, modules, machine, typed))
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

    def parse(listing, data):
        return code.grouped_arm.parse_listing(listing, base, data, count=code.COUNT, parse=code.operation)

    # Change the bytes independently at every instruction. Separately,
    # keep all the bytes and change only LLVM's rendering of an operand.
    for pc in range(code.COUNT):
        changed = bytearray(raw)
        changed[4 * pc] ^= 1
        with reject(f"word {pc}", f"LLVM byte mismatch at {pc}"):
            parse(text, changed)
    with reject("short listing", "wrong LLVM row count"):
        parse(text.rstrip().rsplit("\n", 1)[0], raw)
    with reject("extra instruction", "wrong LLVM row count"):
        parse(text.rstrip() + "\n" + text.rstrip().splitlines()[-1], raw)
    with reject("wrong origin", "LLVM symbol mismatch"):
        parse(text.replace(f"{base:016x} <", f"{base+4:016x} <", 1), raw)
    with reject("address", "bad LLVM row 0"):
        parse(text.replace(f"{base:x}:", f"{base+4:x}:", 1), raw)

    with TemporaryDirectory(prefix="deferred-tests-") as tmp:
        work = Path(tmp)
        edit = work / "edit.txt"
        for label, before, after, reason in (
            ("operand", "x28, x27, [sp", "x28, x26, [sp", "changed deferred LLVM operands"),
            ("branch", f"x10, {base+345*4:#x}", f"x10, {base+346*4:#x}", "changed deferred LLVM operands"),
            ("unaligned", f"x10, {base+345*4:#x}", f"x10, {base+1:#x}", "bad deferred branch"),
        ):
            require(before in text, "missing landmark " + label)
            edit.write_text(text.replace(before, after, 1))
            with reject(label, reason):
                code.generate(image, work, saved=edit)

        # Change the evidence beneath the reader, bypassing the outer
        # inventory so we exercise the input and dependency checks too.
        copy = shutil.copytree(proof, work / "proof")
        for label, filename, change, reason in (
            ("source", "DeferredFrame.lean", lambda s: s + "\n", "source differs"),
            ("omitted", "DeferredLinked.log", lambda s: s.split("\n", 1)[1], "output count"),
            ("unexpected axiom", "DeferredOutput.log",
             lambda s: s.replace("propext", "sorryAx", 1), "unexpected dependencies"),
        ):
            path = copy / filename
            with room_tests.edited(path, change(path.read_text()).encode()), reject(label, reason):
                audit.report(copy, modules, machine, typed)
        obj = copy / "DeferredCode.olean"
        with room_tests.edited(obj, obj.read_bytes() + b" "), reject("object", "changed data"):
            archive.compare(copy / "deferred-report.json", audit.report(copy, modules, machine, typed))

        # A complete timing block may not be relabeled as a different ledger.
        trials = root / "retest/hold-delta"
        seen = set()
        timing._trials(trials, seen)
        lines = (trials / "trials.csv").read_text().splitlines()
        path = work / "trials.csv"
        path.write_text("\n".join([lines[0], *("other," + s.split(",", 1)[1] for s in lines[1:])]) + "\n")
        with reject("reused block", "incomplete or repeated clocks"):
            timing._trials(work, seen)
        path.write_text("\n".join(lines[:-1]) + "\n")
        with reject("short block", "incomplete or repeated clocks"):
            timing._trials(work, set())
    return {"word_edits": code.COUNT, "other_edits": changes[code.COUNT:], "total": len(changes)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().archive), indent=2))
