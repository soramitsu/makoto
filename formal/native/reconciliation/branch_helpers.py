#!/usr/bin/env python3
"""Qualify the pinned ARM branch helpers and check the branch-type mismatch.
Use --portable to check parser observations and optional MAKOTO_TEST_CORRESPONDENCE.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import branch_project as project, decode_bodies as bodies, memory_calls
else:
    import branch_project as project
    import decode_bodies as bodies
    import memory_calls

check, read, canonical, digest = bodies.check, bodies.read, bodies.canonical, bodies.digest
HERE = Path(__file__).resolve().parent
MODELS = ("prior", "recent", "original", "candidate")
LOCAL = ("BranchHelper", "BranchObserved", "BranchChecked", "BranchExecution")
ORIGINAL = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
CANDIDATE = "71682920ade39731d693ad1b66caf32910fc9d2d408e7ba5ca4022e12c6833ed"


def inputs(folder):
    base, full = memory_calls.dependencies(folder)
    raw = read(folder/"arm64"/"observations.json", 16 << 20, "bad observations")
    check(digest(raw) == bodies.OBSERVATIONS and len(full) == 809, "different trajectory")
    return base, full, json.loads(raw)["requests"]


def native(mode, *values):
    return bodies.trajectory.run_checker("reconciliation/branch_tables", [mode], map(canonical, values))


def trials(mode, *values):
    data = (v if isinstance(v, bytes) else canonical(v) for v in values)
    return bodies.trajectory.run_checker("reconciliation/branch_trials", [mode], data)


def aligned(model):
    return trials("aligned", model.encode()).decode()


def probe(requests, piece, snapshot, runtime, gmp, work):
    if __package__:
        from . import regenerated_run
    else:
        import regenerated_run
    raw = trials("requests", requests, piece.encode())
    work.mkdir()
    regenerated_run.sail.prepare(snapshot, runtime, work)
    original = (work/"armv9.c").read_bytes()
    results = {}
    for key in ("snapshot", "aligned"):
        model = original if key == "snapshot" else trials("aligned", original)
        report = regenerated_run.run_probe(work, model, raw, key == "aligned",
                                           regenerated_run.sail.LIB, gmp)
        results[key] = dict(report["observed"], sha256=report["model"])
    return results


def render(models):
    return native("models", models).decode()


def observe(old, new, snapshot):
    if __package__:
        from . import hidden_dispatch
    else:
        import hidden_dispatch
    generated = hidden_dispatch.model(snapshot).decode()
    proposed = aligned(generated)
    check(digest(proposed.encode()) == CANDIDATE, "unexpected C candidate")
    models, sections, profiles = {}, {}, {}
    for key, raw in zip(MODELS, (project.inputs(old, "old"), project.inputs(new, "new"),
                                [generated], [proposed]), strict=True):
        c = len(raw) == 1
        profiles[key] = project.profile(raw[0], c)
        section = project.extract(raw, c)
        sections[key] = section
        models[key] = project.project(section, c)
    return models, sections, profiles


def negative(sections, models):
    trials = [
        ("recent", "AddrTop", "return(55)", "return(56)"),
        ("recent", "AArch64_BranchAddr", "SignExtend(", "ZeroExtend("),
        ("recent", "AArch64_BranchAddr", "[msbit]", "[31]"),
        ("recent", "BranchTo", "_PC = target_vaddress", "_PC = target"),
        ("recent", "BranchTo", "Hint_Branch(branch_type)", "Hint_Branch(BranchType_DIR)"),
        ("recent", "Hint_Branch", "Branchtypetaken = hint;", ""),
        ("recent", "reset", "Branchtypetaken", "BranchTaken"),
        ("original", "AArch64_BranchAddr", "zero_extend(", "sign_extend("),
        ("original", "BranchTo", "z__BranchTaken = true", "z__BranchTaken = false"),
        ("original", "BranchTo", "bool zbranch_taken;", "uint64_t zbranch_taken;"),
        ("original", "BranchTo", "announce(INT64_C(64)", "announce(INT64_C(32)"),
        ("original", "BranchNotTaken", "zbranchtaken = false", "zbranchtaken = true"),
        ("original", "Hint_Branch", "goto cleanup_151892;", "goto missing_label;"),
        ("candidate", "Hint_Branch", "zBranchtypetaken = zhint;", ""),
    ]
    refused = []
    for key, method, before, after in trials:
        sec = sections[key].copy()
        check(sec[method].count(before) == 1, "ambiguous mutation "+before)
        sec[method] = sec[method].replace(before, after)
        try:
            answer = project.project(sec, key in ("original", "candidate"))
        except (ValueError, KeyError):
            pass
        else:
            check(answer != models[key], "undetected mutation "+before)
        refused.append([key, method, before, after])
    return refused


def verify_models(models):
    observed = render(models)
    return {key: observed if key == "BranchObserved" else
            read(HERE/(key+".lean"), 1 << 20, "bad helper source").decode() for key in LOCAL}


def verify_probe(results):
    native("probe", results)


def verify_reports(reports):
    native("reports", reports)


def false_identity(folder, lean, objects=None):
    path = str(folder) if not objects else os.pathsep.join((str(folder), str(objects)))
    bad = folder/"FalseBranch.lean"
    bad.write_text("import BranchObserved\nopen NiuePay.BranchHelper\n"
                   "example : original = recent := by decide +kernel\n")
    proc = subprocess.run([lean/"lean", "-j1", bad.name], cwd=folder, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env=dict(os.environ, LEAN_PATH=path))
    check(proc.returncode and "is false" in proc.stdout, "failed equality control\n"+proc.stdout[-500:])


def verify_extension(ext, memory):
    verify_reports(ext)
    check(memory_calls.verify(memory) == 48 and digest(canonical(memory)) == memory_calls.REPORTS,
          "changed memory dependency reports")


def qualify(base, full, memory, extra, lean, args, path):
    # The dependency on MemoryCallsControls is a separate negative-control module.
    modules = full | memory | extra
    reach = bodies.trajectory.closure(modules, LOCAL[-1])
    check(modules.keys() - reach.keys() == {"MemoryCallsControls"}, "unused proof source")
    folder = path/"proof"
    if args.trusted_objects:
        objects = args.trusted_objects.resolve(strict=True)
        memory_calls.compare_sources(full, objects)
        previous = json.loads(read(args.bundle/"all-reports.json", 8 << 20, "bad reports"))
        check(previous.keys() == full.keys(), "different prior module list")
        bodies.verify(previous, base)
        print("Reusing the 809 locally trusted objects. Rechecking both extensions.", flush=True)
        reports = memory_calls.warm(lean, folder, memory, objects)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), str(objects))),
                   PATH=str(lean)+os.pathsep+os.environ["PATH"])
        for name in LOCAL:
            (folder/(name+".lean")).write_text(extra[name], encoding="utf-8")
            reports[name] = ""
            for command in ([lean/"lean", "-j1", "-s262144", "-o", name+".olean", name+".lean"],
                            [lean/"leanchecker", name]):
                proc = subprocess.run(command, cwd=folder, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True)
                check(proc.returncode == 0, "failed "+name+"\n"+proc.stdout[-1600:])
                reports[name] += proc.stdout
    else:
        objects = None
        reports = bodies.trajectory.replay(modules, folder, lean, args.jobs,
                                                  stack=262144, progress=bodies.trajectory.progress)
        bodies.verify({key: reports[key] for key in full}, base)
    ext = {key: reports[key] for key in extra}
    verify_extension(ext, {key: reports[key] for key in memory})
    if args.controls:
        false_identity(folder, lean, objects)
    return ext


def portable():
    """Observe the source readers independently of the Makoto address and flag checks."""
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--portable", action="store_true", required=True)
    p.parse_args()

    def rejects(test, value, errors=(ValueError,)):
        try:
            test(value)
        except errors:
            return True
        return False

    configs, requests, bodies_in, jump, short = json.loads(native("plan"))
    tops = [project.Config(*row).index() for row in configs]
    outcomes = [json.loads(trials("scenarios", [req])) for req in requests]
    events = []
    for body in bodies_in:
        try:
            proc = project.parse("Hint_Branch", "function Hint_Branch hint = { "+body+" }", False)
            code = project.Run(False, {"Hint_Branch": proc}, project.Config(*configs[0]))
            code.execute("Hint_Branch", [130])
        except ValueError:
            events.append(None)
        else:
            events.append(code.events)
    head = project.SIGNATURES["Hint_Branch"][1]+"\n{ "
    missing = rejects(lambda body: project.parse("Hint_Branch", head+body+" }", True),
                      jump, (ValueError, KeyError))
    truncated = rejects(aligned, short)

    archive = None
    if os.environ.get("MAKOTO_TEST_CORRESPONDENCE"):
        root = Path(os.environ["MAKOTO_TEST_CORRESPONDENCE"])
        base, deps, req = inputs(root)
        bodies.verify(json.loads((root/"all-reports.json").read_bytes()), base)
        memory = root/"arm64"/"memory"
        ext = memory_calls.extension((memory/"memory-calls.json").read_bytes(), deps)
        report = json.loads((root/"arm64"/"branches.json").read_bytes())
        check(report["sources"] == verify_models(report["models"]), "changed branch module")
        verify_probe(report["probes"])
        verify_extension(report["reports"], json.loads((memory/"memory-reports.json").read_bytes()))
        bad_probe = report["probes"] | {"snapshot": report["probes"]["snapshot"] | {"prefix_mask": 0}}
        logs = report["reports"]
        bad_log = logs | {"BranchExecution": logs["BranchExecution"].replace("combined", "fake")}
        archive = [len(report["controls"]), len(ext), len(json.loads(trials("scenarios", req))),
                   len(trials("entry", req, deps["SailPiece00"].encode())),
                   rejects(verify_probe, bad_probe), rejects(verify_reports, bad_log)]
    print(native("controls", [tops, outcomes, events, missing, truncated, archive]).decode(), end="")


BRANCHES = "036f49aa0b9d49d53930406a70b496b978c84c6548786d63b75fa657354be253"


def replay_inputs(folder):
    """Authenticate the projected branch sources against the earlier correspondence."""
    base,full,requests = inputs(folder)
    previous = json.loads(read(folder/"all-reports.json",8<<20,"bad reports"))
    arm = folder/"arm64"
    memory = memory_calls.extension(read(arm/"memory/memory-calls.json",2<<20,"bad memory input"),full)
    prior = json.loads(read(arm/"memory/memory-reports.json",1<<20,"bad memory reports"))
    raw = read(arm/"branches.json",1<<20,"missing branch report")
    check(digest(raw)==BRANCHES,"changed branch report")
    report = json.loads(raw)
    verify_probe(report["probes"])
    extra = verify_models(report["models"])
    files = full|memory|extra
    reachable = bodies.trajectory.closure(files,"BranchExecution")
    parents = dict(trajectory=dict.fromkeys(full), reports=dict.fromkeys(previous), sources=extra,
                   modules=dict.fromkeys(files), reachable=dict.fromkeys(reachable))
    bodies.trajectory.run_checker("reconciliation/branch_tables",["replay"],
                                  [raw,canonical(parents),trials("scenarios",requests)])
    bodies.verify(previous,base)
    verify_extension(report["reports"],prior)
    return base,full,memory,extra,report


def replay(args,lean):
    base,full,memory,extra,report = replay_inputs(args.bundle)
    print("Authenticated 827 source modules and their reports.",flush=True)
    if args.sources_only:
        print("Skipped kernel replay (--sources-only).")
        return
    args.controls = True
    with TemporaryDirectory(prefix="branch-proof-") as temp:
        logs = qualify(base,full,memory,extra,lean,args,Path(temp).resolve())
    native("cold",[logs,report["reports"]])
    print("Checked 27 branch conclusions, 48 memory conclusions and the false equality control.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--replay",action="store_true",help="verify an archived branch projection")
    p.add_argument("--sources-only",action="store_true",help="skip Lean with --replay")
    p.add_argument("--bundle",type=Path,required=True)
    p.add_argument("--lean-bin",type=Path)
    build = ("old","new","snapshot","runtime","gmp","out","memory")
    for name in build:
        p.add_argument("--"+name,type=Path)
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    p.add_argument("--controls", action="store_true")
    p.add_argument("--trusted-objects", type=Path, help="already checked local 809-module cache")
    args = p.parse_args()
    if args.replay:
        if args.controls or any(getattr(args,k) for k in build):
            p.error("--replay takes a correspondence bundle and optional replay settings")
    elif args.sources_only or not all(getattr(args,k) for k in build):
        p.error("to rebuild supply "+", ".join("--"+k for k in build))
    if args.sources_only:
        return replay(args,None)
    if not args.lean_bin:
        p.error("supply --lean-bin for replay")
    lean = args.lean_bin.resolve(strict=True)
    check(subprocess.check_output([lean/"lean", "--version"], text=True).startswith(
        "Lean (version 4.30.0,"), "requires Lean 4.30.0")
    if args.replay:
        return replay(args,lean)
    base, full, requests = inputs(args.bundle)
    models, sections, pins = observe(args.old, args.new, args.snapshot)
    extra = verify_models(models)
    controls = negative(sections, models) if args.controls else []
    memory = memory_calls.extension(read(args.memory, 2 << 20, "bad memory extension"), full)
    with TemporaryDirectory(prefix="arm-branch-") as temp:
        path = Path(temp).resolve()
        probes = probe(requests, full["SailPiece00"], args.snapshot, args.runtime,
                       args.gmp, path/"adapter")
        verify_probe(probes)
        print("Checked both C prefixes and 1,308 cases each.", flush=True)
        ext = qualify(base, full, memory, extra, lean, args, path)
        if args.controls:
            controls.append("false-identity")
    with args.out.open("xb") as out:
        out.write(canonical(dict(models=models, profiles=pins, probes=probes,
                                 controls=controls, reports=ext, sources=extra)))
    print("Checked the projected comparison. Full register equality fails at reset and after step 29.")


if __name__ == "__main__":
    portable() if "--portable" in sys.argv else main()
