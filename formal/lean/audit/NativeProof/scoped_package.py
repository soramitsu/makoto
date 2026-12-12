"""Qualify source-level local bindings with an installed Makoto toolchain."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from fixture_cli import rehearsal_flags


SCOPED = """fn scoped(x: i32, flag: bool) {
    assert ({
        let m = x as int;
        let ok = {
            let m = m + 3;
            let p = flag && m > 2;
            p ==> (x as int) >= 0
        };
        ok && m == x as int
    });
}

fn main() { scoped(-1, true); }
"""
MIXED = """fn compare(x: i32, y: i32) {
    let ordered = x >= y;
    assert ordered ==> 2 * (x as int) - 2 * (y as int) + 1 >= 0;
}

fn main() { compare(7, 7); }
"""
RECURSIVE = """spec fn down(n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else {
        let k = n;
        let k = k - 1;
        down(k)
    }
}

fn main() { assert down(3) == 0; }
"""
MANIFEST = """[package]
name = "scoped_contract"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
"""


def run(pkg, env, *args, code=0):
    result = subprocess.run(args, cwd=pkg, env=env, capture_output=True, text=True)
    if result.returncode != code:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stdout}{result.stderr}")
    return result


def package(root, text):
    (root / "src").mkdir(parents=True)
    (root / "src/main.mkt").write_text(text)
    (root / "Kamotsu.toml").write_text(MANIFEST)


def release_bytes(pkg):
    release = pkg / "target/release"
    files = {p.relative_to(release): p.read_bytes() for p in release.rglob("*") if p.is_file()}
    files[Path("Kamotsu.lock")] = (pkg / "Kamotsu.lock").read_bytes()
    return files


def audit(folder, env, kamotsu, makotoc, text, old, new, ids):
    good, bad = folder / "good", folder / "bad"
    package(good, text)
    if text.count(old) != 1:
        raise ValueError(f"expected one mutation site for {old}")
    package(bad, text.replace(old, new))
    run(good, env, makotoc, "check", good)
    for command in ("check", "build", "run"):
        run(good, env, kamotsu, command)
    if not (good / "target/debug/scoped_contract").is_file():
        raise ValueError("ordinary build did not produce the scoped example")
    run(good, env, kamotsu, "build", "--release", *rehearsal_flags(kamotsu))
    artifact = good / "target/release/scoped_contract"
    ofuda = artifact.with_suffix(".ofuda")
    cert = json.loads(ofuda.read_bytes())
    obligations = cert["obligations"]
    if ([o["id"] for o in obligations] != ids or cert["assumptions"] or
            not cert["toolchain"]["saniwa_profile"].startswith("makoto-linear/") or
            any(o["status"] != "proved" or o["axioms"] for o in obligations)):
        raise ValueError(f"unexpected native certificate for {ids}")
    snapshot = release_bytes(good)
    run(good, env, kamotsu, "verify", *rehearsal_flags(kamotsu), ofuda, artifact)
    rebuilt = folder / "locked"
    package(rebuilt, text)
    shutil.copyfile(good / "Kamotsu.lock", rebuilt / "Kamotsu.lock")
    run(rebuilt, env, kamotsu, "build", "--release", *rehearsal_flags(kamotsu), "--locked")
    run(rebuilt, env, kamotsu, "verify", *rehearsal_flags(kamotsu), rebuilt / ofuda.relative_to(good), rebuilt / artifact.relative_to(good))
    if snapshot != release_bytes(rebuilt):
        raise ValueError("locked artifact, certificate, evidence or lock changed")
    for args in ((makotoc, "check", bad), (makotoc, "emit-c", bad),
                 (kamotsu, "check"), (kamotsu, "build"), (kamotsu, "run")):
        result = run(bad, env, *args, code=1)
        if f"open obligation `{ids[-1]}`" not in result.stderr or result.stdout:
            raise ValueError(f"{args} failed outside the mutated assertion or emitted output")
    if (bad / "target/debug/scoped_contract").exists():
        raise ValueError("the false assertion produced a debug executable")

    # The export identifies every open goal and includes the actual Ukehi terms.
    export = folder / "open"
    run(bad, env, kamotsu, "prove", "--export", export, code=1)
    file, = export.glob("*.json")
    request = json.loads(file.read_bytes())
    if request["obligation"]["id"] != ids[-1] or "let " in request["goal"]["statement"]:
        raise ValueError("unexpected assertion or a surviving let in its regenerated goal")
    print(f"{folder.name} verified {len(ids)}/{len(ids)} and reproduced the release. Rejected {ids[-1]}.")
    return request


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--kamotsu", type=Path, required=True)
    cli.add_argument("--makotoc", type=Path, required=True)
    args = cli.parse_args()
    kamotsu, makotoc = args.kamotsu.resolve(strict=True), args.makotoc.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-scoped-package-") as tmp:
        root = Path(tmp).resolve()
        home = root / "home"
        home.mkdir()
        # Keep host compiler tools available while removing tool directories
        # that would make an installed Lean toolchain discoverable.
        path = [p for p in os.get_exec_path() if os.path.isabs(p) and
                not any(shutil.which(tool, path=p) for tool in ("lean", "lake", "elan"))]
        env = {"HOME": str(home), "PATH": os.pathsep.join(path), "ELAN_HOME": str(root / "absent-elan"),
               "KAMOTSU_EVIDENCE_CACHE": "off"}
        request = audit(root / "scoped", env, kamotsu, makotoc, SCOPED, "m + 3", "m + 4",
                        ["main::scoped#s0.assert.1"])
        if request["obligation"]["claim"].count("let ") != 4:
            raise ValueError("expected four scoped bindings before nonrecursive goal rendering")
        audit(root / "mixed", env, kamotsu, makotoc, MIXED, "+ 1 >= 0", "- 1 >= 0",
              ["main::compare#s1.assert.1"])
        request = audit(root / "recursive", env, kamotsu, makotoc, RECURSIVE, "down(3) == 0", "down(3) == 1",
                        ["main::down#d.termination.1", "main::main#s0.assert.1"])
        definition, = request["spec_functions"]
        linkage = (r"def m_main\.sf_down \((\w+) : Int\) : Int :=.*?let (\w+) : Int := \1;\s*"
                   r"let (\w+) : Int := \2 - \(1 : Int\);\s*MakotoPkg\.m_main\.sf_down \3\b")
        match = re.search(linkage, definition["definition"], re.DOTALL)
        if (definition["source"] != "main::down" or definition["lean"] not in request["goal"]["statement"]
                or not match or len(set(match.groups())) != 3):
            raise ValueError("recursive declaration lost its two distinct, linked local bindings")


if __name__ == "__main__":
    main()
