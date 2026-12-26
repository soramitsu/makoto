"""Assemble the pinned Makoto sources and repeat the full library proof survey."""
import argparse
import csv
import json
from pathlib import Path
import tempfile
import tomllib

import verify


def prepare(root, dest, revision="HEAD"):
    """Export tracked packages and the exact independent commits selected by this revision."""
    verify.check(not dest.exists() and not dest.is_symlink(), "Choose a fresh destination")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        stage = Path(tmp) / "makoto"
        verify.export_tree(root, stage, revision, "libraries", "examples/norito", "std")
        libs = stage / "libraries"
        pins = tomllib.loads((libs / "sources.toml").read_text())["libraries"]
        ports = tomllib.loads((libs / "patches/ports.toml").read_text())
        verify.check(ports.keys() <= pins.keys(), "Unrecognized development patch")
        for name, pin in pins.items():
            repo = root / "libraries" / name
            verify.check((repo / ".git").exists(), f"Missing independent checkout {repo}")
            if name in ports:
                patch = ports[name]
                verify.check(patch["revision"] == pin["revision"], f"Stale port for {name}")
                pin = dict(pin, port=patch["patch_sha256"])
            verify.export_pin(repo, libs / name, pin, libs / "patches")
        stage.rename(dest)


def read_survey():
    inventory = json.loads((verify.HERE / "inventory.json").read_bytes())
    drivers = {"libraries/" + name: ref for name, ref in inventory["drivers"].items()}
    programs = {}
    with (verify.HERE / "survey.csv").open() as source:
        for row in csv.DictReader(source):
            name = row["package"]
            path = Path(name)
            verify.check(not path.is_absolute() and ".." not in path.parts
                         and name not in programs, f"Invalid survey entry {name}")
            verify.check(row["open"] == "0" and int(row["replayed"]) > 0,
                         f"Incomplete result for {name}")
            expected = dict(total=int(row["replayed"]), profile=row["profile"],
                            source_tree=row["source_tree"], expected=row["goal_inventory"])
            if name in drivers:
                ref = drivers[name]
                verify.check(all(ref[k] == v for k, v in expected.items()), f"Driver drift in {name}")
                verify.check(ref["prior_total"] == int(row["prior_goals"])
                             and ref["prior_open"] == int(row["prior_open"])
                             and ref.get("load_error", "") == row["prior_load_error"],
                             f"Driver baseline drift in {name}")
                expected = ref
            else:
                verify.check(row["prior_goals"] == row["matched_prior_rows"] == row["replayed"]
                             and row["prior_open"] == "0" and not row["prior_load_error"],
                             f"Unexpected baseline change in {name}")
            programs[name] = expected
    verify.check(len(programs) == 167 and drivers.keys() <= programs.keys(), "Incomplete survey")
    return programs, drivers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path, help="assembled Makoto root, new with --prepare-from")
    parser.add_argument("--prepare-from", type=Path, help="Makoto checkout with all pinned commits locally")
    parser.add_argument("--kamotsu", type=Path, help="frozen compiler for live replay")
    parser.add_argument("--slot", type=Path, help="shared compiler queue wrapper")
    parser.add_argument("--package", action="append", help="one survey path, repeatable")
    args = parser.parse_args()
    programs, drivers = read_survey()
    if not args.kamotsu and (not args.prepare_from or args.package):
        parser.error("Supply --kamotsu for replay or --prepare-from for assembly")
    if args.package:
        verify.check(set(args.package) <= programs.keys(), "Unknown survey package")
        programs = {name: programs[name] for name in args.package}
    if args.prepare_from:
        prepare(args.prepare_from.resolve(), args.tree.absolute())
        print(f"Prepared {args.tree}", flush=True)
    if args.kamotsu:
        compiler = args.kamotsu.resolve(strict=True)
        digest = verify.sha(compiler)
        print(f"Compiler SHA-256 {digest}", flush=True)
        total = sum(verify.replay(args.tree.resolve(), name, compiler, args.slot, ref,
                                  driver=name in drivers) for name, ref in programs.items())
        verify.check(verify.sha(compiler) == digest, "Compiler changed during replay")
        print(f"{len(programs)} packages, {total} replayed including repeated dependencies")


if __name__ == "__main__":
    main()
