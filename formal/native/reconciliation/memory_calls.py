#!/usr/bin/env python3
"""Replay normal Sail/C memory projections over the pinned retail correspondence.
Use --sail and --snapshot to rebuild the projection and exercise changed inputs.
Use --controls and --memory to exercise the archived evidence without Lean.
Use --extension instead to replay the pinned source bundle without Z3.
"""
import argparse
import json
import os
from pathlib import Path
import sys
import subprocess

if __package__:
    from . import decode_bodies as prior
else:
    import decode_bodies as prior

check, digest, canonical, read = prior.check, prior.digest, prior.canonical, prior.read
trajectory = prior.trajectory
HERE = Path(__file__).resolve().parent
ORDER = tuple("MemoryCalls"+name for name in (
    "", "Observed", "Bound", "Offsets", "UXTX", "Bytes", "Proof", "Parts", "PartRows", "Lower",
    "Alignment",
    "Sites", "Run", "Controls"))
GENERATED = {"MemoryCallsObserved", "MemoryCallsPartRows", "MemoryCallsControls", "MemoryCallsOffsets"}
EXTENSION = "4932246fa3add5e14032eec75c146e42d31763be49114c1b0e0a75d0d49f0fcb"
REPORTS = "2d2ca0731af677e1b70aad0eac01b0b8f2e2d9b5d902387711e1a8630a82c4f4"
CHECKER = "reconciliation/memory_reports"


def dependencies(archive):
    base = trajectory.with_handlers(trajectory.checked(
        read(archive/"trajectory.json", trajectory.MAX_SOURCE, "bad trajectory")))
    bodies = prior.assemble(base, read(archive/"bodies.json", 1 << 20, "bad body sources"))
    files = prior.with_effects(bodies, read(archive/"effects.json", 1 << 20, "bad effect sources"))
    check(len(files) == 809, "changed prior closure")
    return base, files


def local():
    return {key: read(HERE/(key+".lean"), 1 << 20, "missing module "+key).decode("utf-8")
            for key in ORDER if key not in GENERATED}


def fresh(archive, sail, snapshot):
    if __package__:
        from . import memory_sources as ms, memory_single, memory_controls, memory_alignment, memory_offset
    else:
        import memory_sources as ms
        import memory_single
        import memory_controls
        import memory_alignment
        import memory_offset
    pairs, rows, helpers, offsets, align = ms.inputs(archive, sail, snapshot)
    offset_programs = memory_offset.generate(offsets)
    predicates = memory_alignment.compare(align)
    print(f"Projected 128 UXTX cases and {predicates} alignment cases.", flush=True)
    programs, branches, hist = ms.generate(pairs, rows)
    print("Projected 258 memory requests and 464 paths on each side.", flush=True)
    parts, lengths, total = memory_single.generate(helpers)
    print(f"Projected {total} symbolic helper cases through MemSingle.", flush=True)
    controls, coordinated = memory_controls.generate(pairs, rows)
    rejected = memory_controls.reject(pairs, rows, helpers, offsets, align)
    print(f"Rejected {len(rejected)} one-sided edits. Generated {len(coordinated)} coordinated "
          "changed-input challenges for Lean.", flush=True)
    src = local() | {"MemoryCallsObserved": programs, "MemoryCallsPartRows": parts,
                     "MemoryCallsOffsets": offset_programs,
                     "MemoryCallsControls": controls}
    meta = {
        "z3": ms.z.get_version_string(), "instrs64_sha256": ms.sc.isa_sail.SHA256,
        "v8_base_sha256": ms.sc.BASE, "armv9_c_sha256": ms.sc.hidden_dispatch.hidden.vector_sail.MODEL,
        "snapshot_sha256": ms.sc.hidden_dispatch.hidden.vector_sail.SNAPSHOT,
        "observations_sha256": prior.OBSERVATIONS, "memory_sites": 323,
        "requests": {i: len(rs) for i, rs in rows.items()}, "normal_paths_per_side": branches,
        "event_histogram_per_side": hist, "inner_projection_cases_total": total,
        "inner_partition_length_frequency": lengths,
        "alignment_cases": predicates, "offset_cases": 128, "prelude_sha256": memory_alignment.PRELUDE,
        "builtins_sha256": memory_offset.BUILTINS,
        "inner_body_sha256": {k: [digest(t.encode()) if t else None for t in p]
                              for k, p in (helpers | offsets | align).items()},
        "one_sided_rejections": rejected, "coordinated_mutations": coordinated}
    return canonical(src), meta


def extension(raw, deps):
    check(digest(raw) == EXTENSION, "different memory extension")
    files = json.loads(raw)
    check(files.keys() == set(ORDER), "different module set")
    for name, src in local().items():
        check(src == files[name], "changed local proof "+name)
    check(not files.keys() & deps.keys(), "shadowed prior proof")
    joined = deps | files
    check(trajectory.closure(joined, ORDER[-1]).keys() == joined.keys(), "unused proof module")
    return files


def compare_sources(deps, objects):
    # This is a convenience for a local cache ALREADY trusted and checked.
    # Equal source bytes do not prove that a given .olean came from that source.
    for name, src in deps.items():
        data = read(objects/(name+".lean"), trajectory.MAX_SOURCE, "missing cache source "+name)
        check(data == src.encode(), "different cached source "+name)
        obj = objects/(name+".olean")
        check(obj.is_file() and not obj.is_symlink() and obj.stat().st_size, "missing object "+name)


def warm(lean, dest, files, objects):
    dest.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(dest), str(objects))),
               PATH=str(lean)+os.pathsep+os.environ["PATH"])
    reports = {}
    for name in ORDER:
        print(f"Checking {name}", flush=True)
        (dest/(name+".lean")).write_text(files[name], encoding="utf-8")
        reports[name] = ""
        for cmd in ([lean/"lean", "-j1", "-s262144", "-o", name+".olean", name+".lean"],
                    [lean/"leanchecker", name]):
            process = subprocess.run(cmd, env=env, cwd=dest, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True)
            reports[name] += process.stdout
            (dest/(name+".log")).write_text(reports[name], encoding="utf-8")
            check(process.returncode == 0, f"kernel check failed: {name}\n{process.stdout[-1600:]}")
    return reports


def verify(reports):
    return int(trajectory.run_checker(CHECKER, ["verify"], [canonical(reports)]))


def controls():
    """Observe the native edit plan against the authenticated archive and file cache."""
    from tempfile import TemporaryDirectory
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", required=True)
    parser.add_argument("--archive", type=Path, required=True, help="prior correspondence directory")
    parser.add_argument("--memory", type=Path, required=True, help="memory extension evidence directory")
    args = parser.parse_args()
    _, deps = dependencies(args.archive)
    raw = read(args.memory/"memory-calls.json", 1 << 20, "bad memory extension")
    files = extension(raw, deps)
    evidence = read(args.memory/"memory-reports.json", 1 << 20, "bad memory reports")
    check(digest(evidence) == REPORTS, "different extension reports")
    reports = json.loads(evidence)
    observations = [len(deps | files), verify(reports)]

    def observe(test, *inputs):
        try:
            test(*inputs)
        except ValueError as error:
            observations.append(str(error))
        else:
            observations.append("")

    observe(extension, raw+b" ", deps)
    edits = json.loads(trajectory.run_checker(CHECKER, ["plan"], []))

    def edit(table, change):
        key, before, after = change
        value = table[key].replace(before, after, 1)
        check(value != table[key], "missing mutation target "+key)
        return table | {key: value}

    for change in edits[:3]:
        observe(extension, canonical(edit(files, change)), deps)
    observe(extension, raw, deps | {"MemoryCalls": "import Std\n"})
    prior_name = "ConditionCoverage"
    observe(extension, raw, {k: v for k, v in deps.items() if k != prior_name})
    with TemporaryDirectory(prefix="memory-control-") as tmp:
        folder = Path(tmp)
        source = folder/(prior_name+".lean")
        source.write_text("import Std\n")
        observe(compare_sources, {prior_name: deps[prior_name]}, folder)
        source.write_text(deps[prior_name], encoding="utf-8")
        observe(compare_sources, {prior_name: deps[prior_name]}, folder)
    key = "MemoryCallsRun"
    observe(verify, {k: v for k, v in reports.items() if k != key})
    for change in edits[3:]:
        observe(verify, edit(reports, change))
    observe(verify, reports | {key: reports[key]+"warning: extra output\n"})
    print(trajectory.run_checker(CHECKER, ["controls"], [canonical(observations)]).decode(), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True, help="prior correspondence directory")
    parser.add_argument("--out", type=Path, required=True, help="new evidence directory")
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--objects", type=Path, help="trusted prior replay directory for incremental use")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 21), help="cold replay workers")
    parser.add_argument("--sources-only", action="store_true")
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--sail", type=Path, help="pinned instrs64.sail in arm-v9.4-a/src")
    choice.add_argument("--extension", type=Path, help="pinned memory-calls.json")
    parser.add_argument("--snapshot", type=Path, help="pinned armv9.c.gz")
    args = parser.parse_args()
    if bool(args.sail) != bool(args.snapshot):
        parser.error("pass --sail and --snapshot together")
    if not args.sources_only and not args.lean_bin:
        parser.error("supply --lean-bin or select --sources-only")
    if args.objects and (args.sources_only or args.jobs != 1):
        parser.error("--objects requires single-worker replay")
    out = args.out.resolve()
    out.mkdir()
    base, deps = dependencies(args.archive)
    if args.sail:
        raw, meta = fresh(args.archive, args.sail, args.snapshot)
        (out/"inputs.json").write_bytes(canonical(meta))
    else:
        raw = read(args.extension, 1 << 20, "bad memory extension")
    files = extension(raw, deps)
    (out/"memory-calls.json").write_bytes(raw)
    print(f"Authenticated {len(deps)} prior and {len(files)} extension modules.", flush=True)
    if args.sources_only:
        print("Skipped kernel replay (--sources-only).")
        return
    lean = args.lean_bin.resolve(strict=True)
    version = subprocess.check_output([lean/"lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    os.environ["LEAN_NUM_THREADS"] = "1"
    if args.objects:
        objects = args.objects.resolve(strict=True)
        compare_sources(deps, objects)
        archived = json.loads(read(args.archive/"all-reports.json", 2 << 20, "missing prior reports"))
        check(archived.keys() == deps.keys(), "different prior reports")
        prior.verify(archived, base)
        print("Trusting the existing 809 compiled dependencies. Checked source bytes and prior reports.",
              flush=True)
        reports = warm(lean, out/"lean", files, objects)
    else:
        all_reports = trajectory.replay(deps | files, out/"lean", lean, args.jobs,
                                                stack=262144, progress=trajectory.progress)
        prior.verify({k: all_reports[k] for k in deps}, base)
        reports = {k: all_reports[k] for k in files}
        (out/"all-reports.json").write_bytes(canonical(all_reports))
    count = verify(reports)
    evidence = canonical(reports)
    check(digest(evidence) == REPORTS, "different extension reports")
    (out/"memory-reports.json").write_bytes(evidence)
    summary = dict(lean=version, extension_sha256=digest(raw), reports_sha256=digest(evidence),
                   prior_modules=len(deps), checked_modules=len(files)+(0 if args.objects else len(deps)),
                   trusted_cached_modules=len(deps) if args.objects else 0,
                   extension_axiom_reports=count, regenerated_and_mutated=bool(args.sail),
                   memory_sites=323, memory_requests=258, projected_steps=20069979, output_bytes=96,
                   scope="Normal little-endian helper projections with stable flat MemSingle contracts")
    (out/"summary.json").write_bytes(canonical(summary))
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    controls() if "--controls" in sys.argv else main()
