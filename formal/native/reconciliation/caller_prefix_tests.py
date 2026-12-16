#!/usr/bin/env python3
"""Offline mutation checks for the declared third campaign prefix."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import caller_prefix as reader
else:
    import caller_prefix as reader


def check(previous: Path, campaign: Path, scope: str):
    reader._inventory(campaign, scope)
    tested = []

    @contextmanager
    def rejects(label, reason):
        try:
            yield
        except ValueError as error:
            reader.require(reason in str(error), f"unexpected rejection for {label}: {error}")
            tested.append(label)
        else:
            raise ValueError("accepted " + label)

    with TemporaryDirectory(prefix="caller-clock-") as scratch:
        root = shutil.copytree(campaign, Path(scratch) / "copy")
        stage = root / "study/comparisons/delta/first"
        manifest = stage / "manifest.json"
        trial = stage / "trials.csv"

        other = "slices" if scope != "slices" else "matched-first"
        with rejects("wrong scope", "timing files disagree"):
            reader._inventory(root, other)
        with rejects("unknown scope", "unknown timing scope"):
            reader._inventory(root, "custom")

        @contextmanager
        def edited(file, replacement):
            saved = file.read_bytes()
            try:
                file.write_bytes(replacement)
                yield
            finally:
                file.write_bytes(saved)

        with edited(root / "scope.json", reader.declaration(other)), rejects("relabeled", "changed timing"):
            reader._inventory(root, scope)
        with edited(manifest, manifest.read_bytes() + b" "), rejects("manifest", "noncanonical"):
            reader._inventory(root, scope)
        extra = root / "extra.csv"
        extra.write_bytes(trial.read_bytes())
        with rejects("undeclared", "timing files disagree"):
            reader._inventory(root, scope)
        extra.unlink()
        extra.symlink_to(trial)
        with rejects("indirect", "indirect timing input"):
            reader._inventory(root, scope)
        extra.unlink()
        lines = trial.read_bytes().splitlines(keepends=True)
        with edited(trial, b"".join(lines[:-1])), rejects("short", "incomplete or repeated clocks"):
            reader.timing._trials(stage, set())
        seen = set()
        reader.timing._trials(previous / "validation/delta-run", seen)
        reader._history(previous, seen)
        repeat = previous / "retest/study/comparisons/delta/first/trials.csv"
        with edited(trial, repeat.read_bytes()), rejects("prior clocks", "incomplete or repeated clocks"):
            reader.timing._trials(stage, seen)
        trial.unlink()
        with rejects("omitted", "timing files disagree"):
            reader._inventory(root, scope)
    return tested


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--previous", type=Path, required=True)
    p.add_argument("--campaign", type=Path, required=True)
    p.add_argument("--scope", choices=reader.STAGES, required=True)
    args = p.parse_args()
    print(json.dumps(check(args.previous, args.campaign, args.scope), indent=2))
