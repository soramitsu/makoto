"""Verify a false source mutation per mixed goal, invalid ownership and damaged bytes."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import combined_release as releases
import loan_counter as pinned
import loan_matrix

# In goal order. For the two branches, change just the return clause to
# distinguish the branch with n positive from the branch with n zero.
FALSE = {
    "pass": [
        (b"dst = src;", b"dst = 0;"),
        (b"assert dst == src;", b"assert dst == 0;"),
        (b"u32\n    ensures dst == old(src)", b"u32\n    ensures flag == 0"),
        (b"u32\n    ensures dst == old(src)", b"u32\n    ensures flag > 0"),
    ],
    "rotate": [
        (b"tmp = left;\n    left = right;", b"tmp = left;\n    left = 0;"),
        (b"right = tmp;", b"right = 0;"),
        (b"count - 1", b"count - 0"),
        (b"count - 1", b"count - 2"),
        (b"count == 0", b"count == 1"),
        (b"assert x == 17", b"assert x == 9"),
        (b"assert y == 9", b"assert y == 17"),
    ],
    "descend": [
        (b"x = y;", b"x = 0;"),
        (b"n - 1", b"n - 2"),
        (b"n - 1", b"n - 0"),
        (b"ensures dst == old(src)", b"ensures n == 0"),
        (b"assert dst == src;", b"assert dst == 0;"),
        (b"ensures dst == old(src)", b"ensures n > 0"),
    ],
}

INVALID = {
    "pass": [(b"return *owned;", b"return *a;", "E0650"),
             (b"pass(a, &mut dst, &src)", b"pass(a, &mut dst, &dst)", "E0652")],
    "rotate": [(b"right = t;", b"right = right;", "E0650"),
               (b"exchange(&mut x, &mut y);\n        let", b"exchange(&mut x, &mut x);\n        let", "E0652")],
    "descend": [(b"descend(b, a,", b"descend(b, b,", "E0652"),
                (b"write(&mut dst, &src)", b"write(&mut dst, &dst)", "E0652")],
}


def negative(compiler, archive):
    releases.inventory(archive)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        tool = pinned.freeze(compiler, base / "kamotsu", pinned.COMPILER)
        env = dict(os.environ, PATH=str(base / "empty"), ELAN_HOME=str(base / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        for case in releases.CASES:
            work = base / case
            folder = archive / case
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
            goals = json.loads((folder / "inventory.json").read_bytes())["goals"]
            edits = [(old, new, row["id"]) for (old, new), row in zip(FALSE[case], goals, strict=True)]
            rejected = pinned.controls(work, tool, src, work, env, edits)
            for old, new, code in INVALID[case]:
                pinned.require(src.count(old) == 1, "missing ownership control site")
                loan_matrix.check_source(tool, src.replace(old, new), code)
                rejected.append(code)
            print(case, *rejected, flush=True)
        pinned.require(pinned.digest(tool.read_bytes()) == pinned.COMPILER, "changed verifier")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--kamotsu", type=Path, required=True)
    cli.add_argument("--releases", type=Path, required=True)
    args = cli.parse_args()
    negative(args.kamotsu, args.releases)
