"""Export the pinned conformance drivers in a fresh directory and optionally replay them."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tarfile

HERE = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def tree_digest(root):
    """Same mode, filename and content encoding as libraries/checkout.py."""
    check(root.is_dir() and not root.is_symlink(), f"Expected directory {root}")
    digest = hashlib.sha256()
    for path in sorted(root.rglob("*"), key=lambda p: os.fsencode(p.relative_to(root))):
        check(not path.is_symlink() and path.name != ".git", f"Unexpected path {path}")
        if not path.is_dir():
            check(path.is_file(), f"Expected regular file {path}")
            digest.update(b"100755 " if path.stat().st_mode & 0o100 else b"100644 ")
            digest.update(os.fsencode(path.relative_to(root)) + b"\0" + bytes.fromhex(sha(path)))
    return digest.hexdigest()


def goal_digest(goals):
    rows = [[key, *goals[key]] for key in sorted(goals)]
    return hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()


def dependency_digest(goals):
    return goal_digest({k: v for k, v in goals.items() if not k.startswith("main::")})


def patch_copy(folder, patch, digest, strict=True):
    check(sha(patch) == digest, f"Wrong patch for {folder.name}")
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(folder.parent))
    whitespace = "--whitespace=error" if strict else "--whitespace=nowarn"
    subprocess.run(["git", "apply", "--no-index", whitespace, patch.resolve()],
                   cwd=folder, check=True, env=env)


def export_tree(repo, folder, revision, *paths):
    """Read a Git snapshot without changing branches or reading working files."""
    raw = subprocess.check_output(["git", "-C", repo, "archive", "--format=tar", revision, "--", *paths])
    folder.mkdir()
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        for entry in archive:
            path = Path(entry.name)
            check(path.parts and not path.is_absolute() and ".." not in path.parts
                  and ".git" not in path.parts and (entry.isfile() or entry.isdir()), entry.name)
            if entry.isfile():
                target = folder / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as out:
                    shutil.copyfileobj(archive.extractfile(entry), out)
                target.chmod(0o755 if entry.mode & 0o111 else 0o644)


def export_pin(repo, folder, pin, ports):
    revision = pin["revision"]
    export_tree(repo, folder, revision)
    if "sha256" in pin:
        check(tree_digest(folder) == pin["sha256"], f"Wrong source digest for {folder.name}")
    if "port" in pin:
        name = f"{folder.name}-{revision[:8]}-port.patch"
        patch_copy(folder, ports / name, pin["port"], strict=False)


def prepare(libraries, dest, inventory, ports=None):
    """Work from a clean export of the checkout pins with development patches applied."""
    check(not dest.exists() and not dest.is_symlink(), f"Choose a new destination, {dest} exists")
    check(not dest.is_relative_to(libraries), "Keep output outside the source tree")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        stage = Path(tmp) / "libraries"
        stage.mkdir()
        for name, pin in inventory["libraries"].items():
            src = libraries / name
            folder = stage / name
            archive = "revision" in pin and (src / ".git").exists()
            if archive:
                export_pin(src, folder, pin, ports or libraries / "patches")
            else:
                check(src.is_dir() and not src.is_symlink(), f"Missing library {src}")
                check(not (src / ".git").exists(), f"Expected exported directory {src}")
                shutil.copytree(src, folder, symlinks=True)
            actual = tree_digest(folder)
            # Only the historical clean exports need the driver patch. A Git
            # archive must already contain the repair at the recorded revision.
            if not archive and "patch" in pin and actual == pin["before"]:
                patch = HERE / "patches" / (name + ".patch")
                patch_copy(folder, patch, pin["patch"])
                actual = tree_digest(folder)
            check(actual == pin.get("after", pin["before"]), f"{name} input digest differs")
        stage.rename(dest)


def verify_replay(data, before, *, driver=True):
    check(not data["definition_admission_error"] and not data["unadmitted_definitions"],
          "Unadmitted definitions")
    goals = {o["id"]: [o["goal_digest"], o["replayed"], o["evidence_profile"], o["open_reason"]]
             for o in data["obligations"]}
    check(0 < len(goals) == data["total"] == len(data["obligations"]), "Missing or duplicate goals")
    check(data["profile"] == before["profile"], "Wrong package proof profile")
    failed = [key for key, g in goals.items() if g[1] is not True]
    check(not failed, f"{len(failed)} open obligations, including {failed[:3]}")
    check(data["replayed"] == len(goals) and data["open"] == 0, "Inconsistent replay counters")
    if "dependencies" in before:
        check(dependency_digest(goals) == before["dependencies"], "A linked library goal changed")
    if driver:
        check(any(k.startswith("main::") for k in goals), "Missing driver goals")
    return goals


def verify_report(data, before, *, driver=True):
    goals = verify_replay(data, before, driver=driver)
    check(data["total"] == before.get("total"), "Unexpected total goal count")
    check(data["source_tree"] == before.get("source_tree"), "Different source tree")
    check(goal_digest(goals) == before.get("expected"), "Driver obligation inventory differs")
    return len(goals)


def replay(libraries, target, compiler, slot, expected, *, driver=True):
    argv = ([slot] if slot else []) + [compiler, "--package", libraries / target,
                                       "--message-format", "json", "proof-coverage"]
    env = dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="2")
    result = subprocess.run(argv, env=env, stdout=subprocess.PIPE, stdin=subprocess.DEVNULL)
    if result.returncode:
        raise RuntimeError(f"{target} failed ({result.returncode}) {result.stdout[:500]!r}")
    reports = [v for v in map(json.loads, result.stdout.splitlines())
               if v.get("kind") == "proof-coverage"]
    check(len(reports) == 1, f"Missing or duplicate report for {target}")
    count = verify_report(reports[0], expected, driver=driver)
    print(f"{target}   {count} replayed, no open goals", flush=True)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("libraries", type=Path, help="pinned library checkouts or clean port-patched exports")
    parser.add_argument("output", type=Path, help="new directory for the repaired library copies")
    parser.add_argument("--ports", type=Path, help="port patches, default LIBRARIES/patches")
    parser.add_argument("--kamotsu", type=Path, help="frozen native compiler for replay")
    parser.add_argument("--slot", type=Path, help="shared compiler queue wrapper")
    parser.add_argument("--package", action="append", help="relative driver path, repeatable")
    args = parser.parse_args()
    inventory = json.loads((HERE / "inventory.json").read_bytes())
    todo = inventory["drivers"]
    if args.package:
        check(args.kamotsu and set(args.package) <= todo.keys(), "Select known drivers and a compiler")
        todo = {name: todo[name] for name in args.package}
    check(not args.output.is_symlink(), "Use a fresh output directory")
    out = args.output.resolve()
    prepare(args.libraries.resolve(), out, inventory, args.ports)
    print(f"Prepared {len(inventory['libraries'])} libraries under {out}", flush=True)
    if args.kamotsu:
        compiler = args.kamotsu.resolve(strict=True)
        digest = sha(compiler)
        print(f"Compiler SHA-256 {digest}", flush=True)
        if digest != inventory["compiler"]:
            print("Using a different compiler build from the recorded run", flush=True)
        total = sum(replay(out, name, compiler, args.slot, before) for name, before in todo.items())
        check(sha(compiler) == digest, "Compiler changed during replay")
        print(f"{len(todo)} programs, {total} replayed including repeated dependencies")


if __name__ == "__main__":
    main()
