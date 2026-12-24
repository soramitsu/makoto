"""Exercise the original linear source edits and corrupt proofs using the pinned verifier."""
import argparse
import os
from pathlib import Path
import shutil
import tempfile

import linear_cases
import loan_counter as pinned
import open_boxes_release as releases


def negative(compiler, archive):
    releases.inventory(archive)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        tool = pinned.freeze(compiler, base / "kamotsu", pinned.COMPILER)
        env = dict(os.environ, PATH=str(base / "empty"), ELAN_HOME=str(base / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        for case, _, _, edits in linear_cases.CASES:
            work = base / case
            folder = archive / case.lower()
            root = work / "target/release"
            root.mkdir(parents=True)
            (work / "src").mkdir()
            for name in ("main.mkt", "main.spec.mkt"):
                shutil.copyfile(folder / name, work / "src" / name)
            for name in ("Kamotsu.toml", "Kamotsu.lock"):
                shutil.copyfile(folder / name, work / name)
            for name in ("arith", "arith.ofuda"):
                shutil.copyfile(folder / name, root / name)
            shutil.copytree(folder / "arith.evidence", root / "arith.evidence")
            src = (folder / "main.mkt").read_bytes()
            mutations = [(old, new, goal) for _, old, new, _, _, goal, _ in edits]
            rejected = pinned.controls(work, tool, src, work, env, mutations)
            for old, new, code in linear_cases.INVALID[case]:
                linear_cases.loan_matrix.check_source(tool, linear_cases.changed(src, old, new), code)
                rejected.append(code)
            print(case, *rejected, flush=True)
        pinned.require(pinned.digest(tool.read_bytes()) == pinned.COMPILER, "changed verifier")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--kamotsu", type=Path, required=True)
    cli.add_argument("--releases", type=Path, required=True)
    args = cli.parse_args()
    negative(args.kamotsu, args.releases)
