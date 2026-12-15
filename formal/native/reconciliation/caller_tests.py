#!/usr/bin/env python3
"""Exercise the deferred caller readers with edited copies. No retained code runs."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_archive as archive, caller_prefix_tests, room_tests
else:
    import caller_archive as archive
    import caller_prefix_tests
    import room_tests

audit, require = archive.caller, archive.require


def check(root):
    previous, out = root / "arm", root / "proof"
    modules, meta = audit.generate(previous)
    batch = json.loads((previous / "proof/deferred-report.json").read_bytes())
    archive.rebuilt(previous, out, modules)
    record = audit.report(out, modules, meta, batch)
    archive.prior.compare(out / "caller-report.json", record)
    tested = []

    @contextmanager
    def reject(label, reason):
        try:
            yield
        except ValueError as error:
            require(reason in str(error), f"{label} gave the wrong error {error}")
            tested.append(label)
        else:
            raise ValueError("accepted " + label)

    with TemporaryDirectory(prefix="caller-tests-") as temp:
        work = Path(temp)
        copy = shutil.copytree(out, work / "proof")
        archive.compare_proofs(out, copy)
        for label, filename, before, after, reason in (
            ("frame", "DeferredView.lean", "- 480, 480", "- 464, 464", "source differs"),
            ("counter", "DeferredPath.lean", "≤ 33", "≤ 19", "source differs"),
            ("low status", "DeferredSend.lean", "% 256", "% 128", "source differs"),
            ("restore", "DeferredHandoff.lean", "(z 30)", "(z 29)", "source differs"),
            ("store", "DeferredSlots.lean", "112", "104", "source differs"),
            ("failure", "DeferredFailure.lean", "Prefix.Refusal", "True", "source differs"),
            ("link", "DeferredImage.lean", hex(meta["image"]["panic"]), "0", "source differs"),
            ("axiom", "DeferredSequence.log", "propext", "sorryAx", "unexpected dependencies"),
        ):
            path = copy / filename
            source = path.read_text()
            require(before in source, "missing landmark " + label)
            changed = source.replace(before, after, 1).encode()
            with room_tests.edited(path, changed), reject(label, reason):
                audit.report(copy, modules, meta, batch)
        obj = copy / "DeferredImage.olean"
        with room_tests.edited(obj, obj.read_bytes() + b" "), reject("object", "changed data"):
            archive.prior.compare(copy / "caller-report.json", audit.report(copy, modules, meta, batch))
        with room_tests.edited(obj, b""), reject("rebuild object", "different proof rebuild"):
            archive.compare_proofs(out, copy)
        parent = copy / "DeferredCode.olean"
        with room_tests.edited(parent, b""), reject("batch", "changed batch rebuild"):
            archive.rebuilt(previous, copy, modules)
        (copy / "extra.log").write_bytes(b"")
        with reject("inventory", "caller proof inventory"):
            archive.rebuilt(previous, copy, modules)
        variant = json.loads(json.dumps(meta))
        variant["image"]["calls"][0][2] -= 1
        with reject("schedule", "bound caller"):
            audit.report(copy, modules, variant, batch)

        reader = archive.caller_consistency
        clocks = root / "chains/study/comparisons/delta"
        trial = work / "trial.csv"
        for label, chain, before, after, reason in (
            ("order", False, "retail,1,MR,", "retail,1,RM,", "wrong trial order"),
            ("mix", False, "retail,1,MR,", "balanced,1,MR,", "wrong distribution"),
            ("length", True, "1,MCR,1000000,", "1,MCR,999999,", "wrong chained length"),
            ("duration", True, "1,MCR,1000000,", "1,MCR,1000000,-", "bad duration"),
        ):
            folder = clocks / "chain" if chain else clocks
            source = (folder / "first/trials.csv").read_text()
            require(before in source, "missing clock landmark " + label)
            trial.write_text(source.replace(before, after, 1))
            with reject(label, reason):
                reader.clocks(trial, chain)
        # A positive median with exactly half of the pairs faster still misses.
        tied = reader.summary([(10, 12, 10, 10)] * 60 + [(10, 9, 10, 10)] * 60)
        require(tied["wall"]["rust_over_makoto"] > 1 and not tied["wall"]["passed"]
                and not tied["cpu"]["passed"], "changed strict gate")
    timing = caller_prefix_tests.check(previous, root / "chains", "chains")
    return {"reader_changes": tested, "timing_changes": timing,
            "rejected_bits": meta["controls"]["rejected"],
            "equivalent_bits": len(meta["controls"]["movz_widths"]),
            "lean_instruction_edits": len(meta["controls"]["lean_edits"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().archive), indent=2))
