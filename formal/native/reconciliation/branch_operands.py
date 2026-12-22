#!/usr/bin/env python3
"""Replay the operand interpreter against the integrated retail branch proof.
Read the pinned extension with --extension, or regenerate it from --sail
and --snapshot including the coordinated edits of both implementations.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import branch_replay, memory_calls
else:
    import branch_replay
    import memory_calls

bodies = branch_replay.helpers.bodies
check, read, digest, canonical = bodies.check, bodies.read, bodies.digest, bodies.canonical
HERE = Path(__file__).resolve().parent
ORDER = tuple("BranchOperands"+suffix for suffix in ("", "Observed", "Bound", "Run", "Controls"))
GENERATED = {"BranchOperandsObserved", "BranchOperandsControls"}
EXTENSION = "440b20f390b2361430108fbf4fee2e49cbf466a568364633a7dc2c4eeb2c3dd0"
REPORTS = "ef952a27a2dfd14b3c09f354a7df732fffc07e90be96fe6001d8bbeea85c4611"


def local():
    return {name: read(HERE/(name+".lean"), 1 << 20, "missing proof "+name).decode()
            for name in ORDER if name not in GENERATED}


def fresh(bundle, sail, snapshot):
    if __package__:
        from . import branch_operands_source as source
    else:
        import branch_operands_source as source
    raw = read(bundle/"arm64"/"observations.json", 1 << 20, "missing branch observations")
    check(digest(raw) == bodies.OBSERVATIONS, "different instruction observations")
    obs = json.loads(raw)
    pairs = source.inputs(sail, snapshot, obs)
    rows, counts = source.observed(pairs, obs)
    controls, changed, refused = source.controls(pairs, obs)
    vector = source.sc.hidden_dispatch.hidden.vector_sail
    record = dict(instrs64_sha256=source.sc.isa_sail.SHA256, snapshot_sha256=vector.SNAPSHOT,
                  armv9_c_sha256=vector.MODEL, observations_sha256=bodies.OBSERVATIONS,
                  branches_sha256=branch_replay.BRANCHES, z3=source.z.get_version_string(),
                  execution={source.NAMES[i]: obs["definitions"]["execution"][str(i)]
                             for i in sorted(source.NAMES)},
                  coordinated_edits=changed, projection_rejections=refused, per_side=counts)
    print("Projected Sail and generated C at 116 sites, 111 requests and 196 paths per side.",
          flush=True)
    print("Compared both inactive GCS profiles. Checked four reader rejections. "
          "Generated four paired challenges for Lean.", flush=True)
    return canonical(local() | {"BranchOperandsObserved": rows, "BranchOperandsControls": controls}), record


def extension(raw, deps):
    check(digest(raw) == EXTENSION, "different operand extension")
    files = json.loads(raw)
    check(set(files) == set(ORDER), "incomplete operand extension")
    for name, src in local().items():
        check(files[name] == src, "changed local proof "+name)
    joined = deps | files
    check(len(joined) == 832 and joined.keys() - bodies.trajectory.closure(
        joined, ORDER[-1]).keys() == {"MemoryCallsControls"}, "wrong operand closure")
    return files


def verify(reports):
    check(set(reports) == set(ORDER), "missing operand reports")
    check(digest(canonical(reports)) == REPORTS, "changed operand replay")
    lines = [s for log in reports.values() for s in log.splitlines()]
    check(len(lines) == 16 and all(line.startswith("'NiuePay.BranchOperands.") and
          line.endswith(("depends on axioms: [propext]", "depends on axioms: [propext, Quot.sound]",
                         "depends on axioms: [propext, Classical.choice, Quot.sound]"))
          for line in lines), "unexpected theorem list or assumptions")


def verify_halt(report):
    expected = [f"'NiuePay.BranchHalt.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in ("exitRequest", "lastSelector", "landing", "operandKind", "retail")]
    check(report.splitlines() == expected, "different terminal branch conclusions or assumptions")


def verify_prefixes(report):
    names = ("cut", "count", "paired", "retail")
    expected = []
    for name in names:
        deps = "propext, Quot.sound" if name == "count" else "propext, Classical.choice, Quot.sound"
        expected.append(f"'NiuePay.BranchPrefixes.{name}' depends on axioms: [{deps}]")
    check(report.splitlines() == expected, "different prefix conclusions or assumptions")


GENERAL = {"BranchArbitrary": ("enabled", "retire", "advance", "paired"),
           "BranchTransfer": ("arbitrary", "reset", "landing", "retail")}


def verify_general(reports):
    check(reports.keys() == GENERAL.keys(), "missing general branch proof")
    for key, names in GENERAL.items():
        expected = []
        for name in names:
            deps = "propext, Quot.sound" if name == "reset" else "propext, Classical.choice, Quot.sound"
            expected.append(f"'NiuePay.{key}.{name}' depends on axioms: [{deps}]")
        check(reports[key].splitlines() == expected, "unexpected theorem or assumptions for "+key)


def warm(lean, path, files, sources, *, extension_order=()):
    # Keep the namespace isolated from arbitrary other modules in the cache.
    # The correspondence between each source and its object remains trusted.
    for deps, objects in sources:
        folder = objects.resolve(strict=True)
        memory_calls.compare_sources(deps, folder)
        for mod in deps:
            obj = mod+".olean"
            (path/obj).symlink_to(folder/obj)
    env = dict(os.environ, LEAN_PATH=str(path), PATH=str(lean)+os.pathsep+os.environ["PATH"])
    reports = {}
    order = ORDER + tuple(name for name in ("BranchHalt", "BranchPrefixes") if name in files)
    order += tuple(key for key in GENERAL if key in files) + extension_order
    check(len(order) == len(files) and set(order) == files.keys(), "incorrect warm replay order")
    for name in order:
        print("Checking "+name, flush=True)
        (path/(name+".lean")).write_text(files[name], encoding="utf-8")
        reports[name] = ""
        for command in ([lean/"lean", "-j1", "-s262144", "-o", name+".olean", name+".lean"],
                        [lean/"leanchecker", name]):
            proc = subprocess.run(command, cwd=path, env=env, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            check(proc.returncode == 0, "failed "+name+"\n"+proc.stdout[-1800:])
            reports[name] += proc.stdout
    return reports


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ("bundle", "out", "lean-bin"):
        p.add_argument("--"+opt, type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--extension", type=Path, help="pinned branch-operands.json")
    mode.add_argument("--sail", type=Path, help="pinned instrs64.sail")
    p.add_argument("--snapshot", type=Path, help="pinned armv9.c.gz")
    p.add_argument("--trusted-objects", type=Path, help="local verified cache of 827 prior modules")
    p.add_argument("--memory-objects", type=Path, help="separate directory of 14 trusted memory modules")
    p.add_argument("--branch-objects", type=Path, help="separate directory of four trusted branch modules")
    p.add_argument("--halt", action="store_true",
                   help="prove the terminal branch kind for the full projected run")
    p.add_argument("--prefixes", action="store_true",
                   help="include --halt and check every prefix for both branch-helper pairs")
    p.add_argument("--arbitrary", action="store_true",
                   help="include --prefixes and prove transfer from arbitrary flat states")
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    args = p.parse_args()
    args.prefixes = args.prefixes or args.arbitrary
    args.halt = args.halt or args.prefixes
    if bool(args.sail) != bool(args.snapshot):
        p.error("use --extension or both --sail and --snapshot")
    if (args.memory_objects or args.branch_objects) and not args.trusted_objects:
        p.error("separate caches require --trusted-objects")
    if args.out.exists():
        p.error("--out must be a new directory")
    lean = args.lean_bin.resolve(strict=True)
    check(subprocess.check_output([lean/"lean", "--version"], text=True).startswith(
        "Lean (version 4.30.0,"), "requires Lean 4.30.0")
    base, full, memory, branch, pinned = branch_replay.inputs(args.bundle)
    deps = full | memory | branch
    print("Authenticated 827 prior modules and reports.", flush=True)
    if args.extension:
        raw = read(args.extension, 1 << 20, "bad operand sources")
        record = None
    else:
        raw, record = fresh(args.bundle, args.sail, args.snapshot)
    files = extension(raw, deps)
    if args.halt:
        files["BranchHalt"] = read(HERE/"BranchHalt.lean", 1 << 20, "missing halt proof").decode()
    if args.prefixes:
        files["BranchPrefixes"] = read(HERE/"BranchPrefixes.lean", 1 << 20, "missing prefix proof").decode()
    if args.arbitrary:
        for key in GENERAL:
            files[key] = read(HERE/(key+".lean"), 1 << 20, "missing proof "+key).decode()
    with TemporaryDirectory(prefix="arm-operands-") as tmp:
        path = Path(tmp).resolve()
        if args.trusted_objects:
            print("Trusting the 827 cached objects. Rechecking the five operand modules.", flush=True)
            if args.halt:
                print("Checking terminal branch state as well.", flush=True)
            reports = warm(lean, path, files, [(full, args.trusted_objects),
                           (memory, args.memory_objects or args.trusted_objects),
                           (branch, args.branch_objects or args.trusted_objects)])
        else:
            entire = bodies.trajectory.kernel.replay(deps | files, path/"lean", lean, args.jobs,
                                                       stack=262144, progress=bodies.trajectory.progress)
            bodies.verify({k: entire[k] for k in full}, base)
            prior = {k: entire[k] for k in branch}
            branch_replay.helpers.verify_extension(prior, {k: entire[k] for k in memory})
            check(prior == pinned["reports"], "changed branch reports")
            reports = {k: entire[k] for k in files}
    if args.halt:
        terminal = reports.pop("BranchHalt")
        verify_halt(terminal)
    if args.prefixes:
        prefixes = reports.pop("BranchPrefixes")
        verify_prefixes(prefixes)
    if args.arbitrary:
        general = {key: reports.pop(key) for key in GENERAL}
        verify_general(general)
    verify(reports)
    summary = dict(sources=EXTENSION, reports=REPORTS, branches=branch_replay.BRANCHES,
                   prior=827, trusted=827 if args.trusted_objects else 0,
                   replayed=5 if args.trusted_objects else 832, fresh=record is not None,
                   conclusions=16, steps=20069979, sites=116, requests=111, paths_per_side=196)
    args.out.mkdir()
    if args.halt:
        summary["replayed"] += 1
        summary["conclusions"] += 5
        summary["halt_sha256"] = digest(files["BranchHalt"].encode())
        (args.out/"halt.log").write_text(terminal)
        print("Checked five terminal conclusions. The archived kind is DIRCALL and the newer kind is RET.")
    if args.prefixes:
        summary["replayed"] += 1
        summary["conclusions"] += 4
        summary["prefixes_sha256"] = digest(files["BranchPrefixes"].encode())
        (args.out/"prefixes.log").write_text(prefixes)
        print("Both projected branch-helper pairs agree internally at all 20,069,980 cuts.")
    if args.arbitrary:
        summary["replayed"] += len(general)
        summary["conclusions"] += sum(len(names) for names in GENERAL.values())
        summary["general"] = {key: digest(files[key].encode()) for key in GENERAL}
        (args.out/"general.json").write_bytes(canonical(general))
        print("Checked arbitrary flat inputs through the supported prefix for matched helper models.")
    (args.out/"branch-operands.json").write_bytes(raw)
    (args.out/"operand-reports.json").write_bytes(canonical(reports))
    (args.out/"summary.json").write_bytes(canonical(summary))
    if record is not None:
        (args.out/"inputs.json").write_bytes(canonical(record))
    print("Checked 16 conclusions, including the projected retail run and four paired edits.")


if __name__ == "__main__":
    main()
