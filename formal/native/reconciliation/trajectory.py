#!/usr/bin/env python3
"""Replay the million-row trajectory with Lean 4.30 and leanchecker.

The primary input is an authenticated source-only bundle. Rebuilding it
from the guarded execution requires the pinned base modules, measured
program and captured steps. In both modes check the entire byte string
before elaborating any text. Never import a supplied object file.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

if __package__:
    from .path_evidence import check, digest, read_regular
else:
    from path_evidence import check, digest, read_regular


# Set only after a full source export, kernel checks and controls.
SOURCES = "53bc0bbda61489ad920295506c85890337d2f6d35ea421e3bba108f8d166c08b"
REPORTS = "4218c87e683ea20a8fd7130aec3d0ee17d4316a9e41d1a90b5193615418344d5"
CHECKPOINTS = "1ea83db269bd3b432f62a959186026169412af54f9fa26992fd7904bc9023ac0"
BOOT = "eeeacff2fd1bbebe83e5f15a0f6f00f34b95dbe00135defb48bd09dc9ad45dec"
STREAM = "365bb50d3349777e42fa3f2c55e4c2510e9e90604680e1ef13b5c2563db6fd27"
HANDLER_MODULES = (
    "SailAddition", "SailAddSites", "SailMemoryRead", "SailMemorySites", "SailMemory",
    "SailMemoryAccess", "SailScalar", "SailScalarSites", "SailVectorLane", "SailVector",
    "SailVectorSites", "SailDirect",
)
HANDLER_SOURCES = "3f4129273d6f5b931a43ed3116a10109eb9d770be325fc93d3abe749be0b2d62"
HANDLER_REPORTS = "e9d96995a8c84d60f45129f0398b791a1b37d57e03970ec3f330ae1d6866acb3"
MAX_SOURCE = 192 << 20
LOCAL = Path(__file__).resolve().parent
ROOT = "TrajectoryLoaded"

sys.path.insert(0, str(LOCAL.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)


def canonical(table):
    return encoded(table) + b"\n"


def proposals(mode, *inputs):
    package = {"blocks": "trajectory_blocks", "pages": "trajectory_pages",
               "joins": "trajectory_sources"}[mode]
    if mode == "joins":
        inputs += tuple((LOCAL / package / (name + ".lean.in")).read_bytes()
                        for name in ("Section", "Call", "Closed"))
    raw = run_checker("reconciliation/" + package, [mode], inputs)
    check(raw.endswith(b"\0"), "incomplete trajectory module")
    for item in raw[:-1].split(b"\0"):
        name, text = item.split(b"\n", 1)
        yield name.decode("ascii"), text.decode()


def closure(files, root=ROOT):
    """Select the reachable source modules in import traversal order."""
    try:
        names = json.loads(run_checker("reconciliation/dispatch_tables",
                                       ["closure",root],[encoded(files)]))
    except ValueError as exc:
        raise ValueError("missing trajectory module in "+root) from exc
    return {name:files[name] for name in names}


def assemble(base, boot, stream, states):
    check(len(boot) == 50542768 and digest(boot) == BOOT, "wrong boot request")
    check(len(stream) == 1303714456 and digest(stream) == STREAM, "wrong step capture")
    check(len(states) == 33 and all(len(s) == 4976 for s in states), "wrong checkpoint length")
    handwritten = {path.stem: read_regular(path, 1 << 20, "bad local source").decode("utf-8")
                   for path in LOCAL.glob("Trajectory*.lean")}
    files = dict(base)
    for group in (handwritten.items(), proposals("blocks", boot),
                  proposals("pages", boot, stream, b"".join(states)),
                  proposals("joins", boot)):
        for name, src in group:
            check(name not in files, f"repeated module {name}")
            files[name] = src
    used = closure(files)
    check(files.keys()-base.keys() <= used.keys(), "unused trajectory input")
    return used


CHECKER = "reconciliation/trajectory_checks"


def checkpoints(run):
    """Read regular files and release the 33 states after whole-capture authentication."""
    sizes = map(int, run_checker(CHECKER, ["sizes"], []).split())
    captures = (read_regular(run/str(i)/"out", size, "bad checkpoint") for i, size in enumerate(sizes))
    data = run_checker(CHECKER, ["checkpoints", CHECKPOINTS], captures)
    check(len(data) == 33*4976, "wrong checkpoint selection")
    return [data[p:p+4976] for p in range(0, len(data), 4976)]


def export(prior, measure, run):
    raw = run_checker("reconciliation/kernel_bundle", ["base", prior], [])
    base = json.loads(raw)["retail"]
    if __package__:
        from .step_replay import continuous
    else:
        from step_replay import continuous
    data = read_regular(measure, 1 << 20, "bad measured program")
    boot, _ = continuous.boot_image(*continuous.seg.fixtures(data)[:2])
    stream = read_regular(run/"instructions.bin", 1303714456, "bad step capture")

    states = checkpoints(run)
    return canonical(assemble(base, boot, stream, states))


def checked(raw):
    check(digest(raw) == SOURCES, "unrecognized trajectory sources")
    return json.loads(raw)


def handler_sources():
    """The local extension has its own identity and cannot replace a base module."""
    extra = {name: read_regular(LOCAL/(name+".lean"), 1 << 20, "bad handler module").decode()
             for name in HANDLER_MODULES}
    check(digest(canonical(extra)) == HANDLER_SOURCES, "changed handler sources")
    return extra


def with_handlers(files):
    extra = handler_sources()
    check(not files.keys() & extra.keys(), "overlapping handler sources")
    joined = files | extra
    check(closure(joined, "SailDirect").keys() == joined.keys(), "unused proof source")
    return joined


def verify(reports, handlers=False):
    if handlers:
        extension = {name: output for name, output in reports.items() if name in HANDLER_MODULES}
        run_checker(CHECKER, ["handlers", HANDLER_REPORTS], [canonical(extension)])
        reports = {name: output for name, output in reports.items() if name not in HANDLER_MODULES}
    run_checker(CHECKER, ["reports", REPORTS], [canonical(reports)])


def progress(name, count, total):
    if count % 25 == 0 or count == total:
        print(f"Replayed {count}/{total} modules through {name}.", flush=True)


def replay(files, directory, lean_bin, jobs, *, stack=262144, progress=progress):
    """Prepare the authenticated modules and collect both checkers' output."""
    directory.mkdir()
    plan = run_checker("reconciliation/kernel_bundle", ["plan"], [encoded(files)], trailing=[directory])
    (directory/"plan").write_bytes(plan)
    command = ["sh", LOCAL/"kernel_bundle/replay.sh", lean_bin, str(jobs), str(stack)]
    reports = {}
    with subprocess.Popen(command, cwd=directory, stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            name = line.strip()
            check(name in files and name not in reports, "unexpected kernel completion")
            reports[name] = (directory/(name+".log")).read_text(encoding="utf-8")
            if progress:
                progress(name, len(reports), len(files))
        check(proc.wait() == 0 and reports.keys() == files.keys(), "incomplete kernel replay")
    return reports


# The issued ARM security manifest pins regenerated_replay.py byte for
# byte. Its cold replay still calls trajectory.kernel.replay.
kernel = SimpleNamespace(replay=replay)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    parser.add_argument("--base", type=Path, help="retail-kernel.json for fresh export")
    parser.add_argument("--measure", type=Path)
    parser.add_argument("--run", type=Path)
    parser.add_argument("--handlers", action="store_true",
                        help="replay direct projected effects and load and store confinement at all 971 sites")
    parser.add_argument("--sources-only", action="store_true", help="authenticate sources without running Lean")
    args = parser.parse_args()
    fresh = (args.base, args.measure, args.run)
    if any(fresh) and not all(fresh):
        parser.error("export requires --base, --measure and --run")
    if not args.sources_only and not args.lean_bin:
        parser.error("--lean-bin is required for proof replay")
    raw = export(*fresh) if all(fresh) else read_regular(args.bundle, MAX_SOURCE, "bad trajectory bundle")
    files = checked(raw)
    if args.handlers:
        files = with_handlers(files)
        print(f"Authenticated {len(HANDLER_MODULES)} additional handler modules. SHA-256 {HANDLER_SOURCES}",
              flush=True)
    if all(fresh):
        with args.bundle.open("xb") as dest:
            dest.write(raw)
    print(f"Authenticated source bundle {SOURCES}. Total modules: {len(files)}", flush=True)
    if args.sources_only:
        print("Skipped proof replay (--sources-only).")
        return
    lean_bin = args.lean_bin.resolve(strict=True)
    version = subprocess.check_output([lean_bin/"lean", "--version"], text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with TemporaryDirectory(prefix="retail-trajectory-") as tmp:
        reports = replay(files, Path(tmp)/"proof", lean_bin, args.jobs)
    verify(reports, args.handlers)
    print("Kernel and leanchecker verified all 20,069,979 steps and the checked Core publication.")
    if args.handlers:
        print("Verified projected handlers at all 971 sites and byte confinement for loads and stores.")


def controls():
    """Exercise the actual readers and assemblers using Makoto control proposals."""
    from unittest.mock import patch

    observer = sys.modules[__name__]
    inputs, kinds, (selected, edits), modes = json.loads(run_checker(CHECKER, ["stimuli"], []))
    replies = []

    def record(operation, *args, **kwargs):
        try:
            operation(*args, **kwargs)
        except ValueError as error:
            replies.append(str(error))
        else:
            replies.append(None)

    with patch.object(json, "loads", side_effect=AssertionError("parsed untrusted input")):
        for raw in inputs:
            record(checked, raw.encode())

    with TemporaryDirectory() as tmp, patch.object(subprocess, "check_output",
                                                   side_effect=AssertionError("launched Lean")):
        path = Path(tmp)/"data"
        for kind in kinds:
            if kind == "large":
                with path.open("wb") as out:
                    out.truncate(MAX_SOURCE+1)
            elif kind == "link":
                path.symlink_to(__file__)
            elif kind == "fifo":
                os.mkfifo(path)
            elif kind == "directory":
                path.mkdir()
            else:
                path.write_bytes(b"{}")
            with patch.object(sys, "argv", ["trajectory.py", "--bundle", str(path), "--lean-bin", tmp]):
                record(main)
            path.rmdir() if kind == "directory" else path.unlink()

    sizes = [542544, 3819294]*15 + [542544, 1391294, 542544]
    empty = {n: bytes(n) for n in set(sizes)}
    hasher = sha256()
    for size in sizes:
        hasher.update(empty[size])

    def read(path, size, _):
        data = empty[size]
        if path == Path(str(selected))/"out" and edit is not None:
            if edit == "short":
                return data[:-1]
            return data[:edit]+b"X"+data[edit+1:]
        return data

    with patch.object(observer, "read_regular", read), patch.object(observer, "CHECKPOINTS", hasher.hexdigest()):
        edit = None
        records = checkpoints(Path("."))
        for edit in edits:
            record(checkpoints, Path("."))

    handlers = list(handler_sources())
    with patch.object(observer, "read_regular", return_value=b"def unused := 1"):
        record(with_handlers, {})
    record(with_handlers, {"SailDirect": ""})
    record(verify, {}, handlers=True)
    with patch.object(observer, "run_checker", side_effect=AssertionError("unauthenticated input")):
        record(assemble, {}, b"", b"", [])
        raw = bytes(50542768)
        record(assemble, {}, raw, b"", [])
        with patch.object(observer, "BOOT", digest(raw)):
            record(assemble, {}, raw, b"", [])
    record(closure, {ROOT: "import Unchecked\n"})
    record(verify, {ROOT: "no axioms"})
    for mode in modes:
        with patch.object(observer, "run_checker", return_value=b"M\nimport Std\n"):
            record(list, proposals(mode, b""))
    identities = encoded([handlers, HANDLER_MODULES, list(map(len, records))])
    print(run_checker(CHECKER, ["controls"], [encoded(replies), identities, b"".join(records)]).decode(), end="")

    if os.environ.get("LEAN_BIN"):
        tool = Path(os.environ["LEAN_BIN"]).resolve()/"lean"
        with TemporaryDirectory(prefix="wrong-specialization-") as tmp:
            code = (LOCAL/"TrajectoryRefl.lean").read_bytes()
            (Path(tmp)/"Broken.lean").write_bytes(run_checker(CHECKER, ["broken"], [code]))
            result = subprocess.run([tool, "-j1", "Broken.lean"], capture_output=True, cwd=tmp,
                                    env=dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1"))
            answer = run_checker(CHECKER, ["rejection", str(result.returncode)], [result.stdout+result.stderr])
            print(answer.decode(), end="")

    if os.environ.get("MAKOTO_TEST_TRAJECTORY"):
        raw = Path(os.environ["MAKOTO_TEST_TRAJECTORY"]).read_bytes()
        files = checked(raw)
        local = all(files[p.stem] == p.read_text() for p in LOCAL.glob("Trajectory*.lean"))
        status = encoded([closure(files) == files, len(with_handlers(files)), canonical(files) == raw,
                          local, list(files)])
        data = [raw, status, files["RetailTrajectory"].encode(), files[ROOT].encode()]
        offsets = run_checker(CHECKER, ["closed"], data)
        replies.clear()
        for pos in map(int, offsets.split()):
            record(checked, raw[:pos]+b"X"+raw[pos+1:])
        print(run_checker(CHECKER, ["changed"], [encoded(replies)]).decode(), end="")


if __name__ == "__main__":
    controls() if sys.argv[1:] == ["--controls"] else main()
