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
    from . import regenerated_tokens as tokens, decode_bodies as bodies
else:
    import regenerated_tokens as tokens
    import decode_bodies as bodies

check, read, canonical, digest = bodies.check, bodies.read, bodies.canonical, bodies.digest
HERE = Path(__file__).resolve().parent
MODELS = ("prior", "recent", "original", "candidate")
LOCAL = ("BranchHelper", "BranchObserved", "BranchChecked", "BranchExecution")
ORIGINAL = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
CANDIDATE = "71682920ade39731d693ad1b66caf32910fc9d2d408e7ba5ca4022e12c6833ed"


# Imported replay clients build from checkout sources. Each launcher
# supplies its own checked executable only to its private observer.
_MEMORY_TOOL = _OPERAND_TOOL = None


def _archive(tool, package, mode, inputs, paths):
    if tool is None:
        return bodies.run_checker("reconciliation/"+package, [mode, *paths], inputs)
    with TemporaryDirectory(prefix="archive-input-") as temp:
        files = []
        for i, data in enumerate(inputs):
            path = Path(temp)/str(i)
            path.write_bytes(data)
            files.append(path)
        proc = subprocess.run([tool, mode, *paths, *files], capture_output=True)
        check(proc.returncode == 0 and proc.stdout, proc.stderr.decode().strip() or "invalid "+package+" input")
        return proc.stdout


def _memory(mode, *inputs, paths=()):
    return _archive(_MEMORY_TOOL, "memory_archive", mode, inputs, paths)


def _operand(mode, *inputs, paths=()):
    return _archive(_OPERAND_TOOL, "branch_archive", mode, inputs, paths)


def operand_extension(raw, deps):
    files = json.loads(_operand("extension", raw, paths=(HERE,)))
    joined = deps | files
    reach = bodies.closure(joined, "BranchOperandsControls")
    _operand("closure", canonical(list(joined)), canonical(list(reach)))
    return files


def operand_warm(lean, path, files, sources, *, extension_order=()):
    # Link only the checked module names, keeping other cache entries off
    # the Lean search path. This still assumes the caller trusts the objects.
    for deps, objects in sources:
        folder = objects.resolve(strict=True)
        memory_cache(deps, folder)
        for key in deps:
            (path/(key+".olean")).symlink_to(folder/(key+".olean"))
    raw = canonical(files)
    order = _operand("stage", raw, canonical(extension_order), paths=(path,))
    subprocess.run(["sh", HERE/"memory_archive/replay.sh", path, lean], input=order, check=True)
    return json.loads(_operand("logs", raw, order, paths=(path,)))


def _observe_operands(work):
    """Bind the verified prior module graph and warm or cold Lean worker."""
    args = json.loads((work/"options").read_bytes())
    controls = "controls" in args
    folder = Path(os.environ["MAKOTO_TEST_CORRESPONDENCE"] if controls else args["bundle"])
    base, full, memory, branch, pinned = replay_inputs(folder)
    deps = full | memory | branch
    operand_extension((work/"branch-operands.json").read_bytes(), deps)
    if controls:
        return
    print(_operand("notice", canonical(args)).decode(), end="", flush=True)
    files = json.loads((work/"modules").read_bytes())
    lean = Path(args["lean-bin"]).resolve(strict=True)
    if "trusted-objects" in args:
        cache = Path(args["trusted-objects"])
        path = work/"warm"
        path.mkdir()
        reports = operand_warm(lean, path, files, [(full, cache),
            (memory, Path(args.get("memory-objects", cache))),
            (branch, Path(args.get("branch-objects", cache)))])
    else:
        entire = bodies.replay(deps | files, work/"cold", lean, int(args.get("jobs", 1)))
        bodies.verify({k: entire[k] for k in full}, base)
        prior = {k: entire[k] for k in branch}
        verify_extension(prior, {k: entire[k] for k in memory})
        check(prior == pinned["reports"], "changed branch reports")
        reports = {k: entire[k] for k in files}
    (work/"reports").write_bytes(canonical(reports))


def memory_dependencies(folder):
    base = bodies.direct_sources(folder/"trajectory.json")
    body = bodies.assemble(base, read(folder/"bodies.json", 1 << 20, "bad body sources"))
    files = bodies.with_effects(body, read(folder/"effects.json", 1 << 20, "bad effect sources"))
    _memory("prior", canonical(list(files)))
    return base, files


def memory_extension(raw, deps):
    files = json.loads(_memory("extension", canonical(list(deps)), raw, paths=(HERE,)))
    joined = deps | files
    reach = bodies.closure(joined, "MemoryCallsControls")
    _memory("connected", canonical(list(joined)), canonical(list(reach)))
    return files


def memory_cache(deps, objects):
    _memory("cache", bodies.encoded(deps), paths=(objects,))


def memory_warm(lean, dest, files, objects):
    dest.mkdir()
    dest = dest.resolve(strict=True)
    order = _memory("stage", canonical(files), paths=(dest,))
    subprocess.run(["sh", HERE/"memory_archive/replay.sh", dest, lean, objects],
                   input=order, check=True)
    return json.loads(_memory("logs", paths=(dest,)))


def memory_reports(mode, *data):
    return bodies.run_checker("reconciliation/memory_reports", [mode], data)


def _observe_probes(work, raw, deps, evidence, modules):
    observations = [modules, int(memory_reports("verify", evidence))]
    for operation, key, *args in json.loads(_memory("probes", raw, evidence, memory_reports("plan"))):
        try:
            if operation == "extension":
                memory_extension(key.encode(), deps)
            elif operation == "shadow":
                memory_extension(raw, deps | {key: args[0]})
            elif operation == "missing":
                memory_extension(raw, {k: v for k, v in deps.items() if k != key})
            elif operation == "cache":
                source = deps[key]
                (work/(key+".lean")).write_text(source if args[0] is None else args[0], encoding="utf-8")
                memory_cache({key: source}, work)
            elif operation == "verify":
                memory_reports("verify", canonical(key))
            else:
                raise RuntimeError("unknown memory probe")
        except ValueError as error:
            observations.append(str(error))
        else:
            observations.append("")
    print(memory_reports("controls", canonical(observations)).decode(), end="")


def _observe_memory(work):
    """Bind prior proof readers, the import graph, and the Lean workers."""
    args = json.loads((work/"options").read_bytes())
    archive = Path(args["archive"])
    base, deps = memory_dependencies(archive)
    if "controls" in args:
        root = Path(args["memory"])
        raw = read(root/"memory-calls.json", 1 << 20, "bad memory extension")
        files = memory_extension(raw, deps)
        evidence = read(root/"memory-reports.json", 1 << 20, "bad memory reports")
        _memory("reports", evidence)
        return _observe_probes(work, raw, deps, evidence, len(deps | files))

    dest = Path(args["out"]).resolve(strict=True)
    raw = read(Path(args.get("extension", work/"generated")), 1 << 20, "bad memory extension")
    files = memory_extension(raw, deps)
    (dest/"memory-calls.json").write_bytes(raw)
    print(f"Authenticated {len(deps)} prior and {len(files)} extension modules.", flush=True)
    if "sources-only" in args:
        return
    lean = Path(args["lean-bin"]).resolve(strict=True)
    version = subprocess.check_output([lean/"lean", "--version"], text=True).strip()
    _memory("version", paths=(version,))
    (work/"version").write_text(version)
    os.environ["LEAN_NUM_THREADS"] = "1"
    if "objects" in args:
        objects = Path(args["objects"]).resolve(strict=True)
        memory_cache(deps, objects)
        prior = json.loads(read(archive/"all-reports.json", 2 << 20, "missing prior reports"))
        _memory("cached", canonical(list(deps)), canonical(list(prior)))
        bodies.verify(prior, base)
        print(f"Trusting the existing {len(deps)} compiled dependencies. Checked source bytes and prior reports.",
              flush=True)
        reports = memory_warm(lean, dest/"lean", files, objects)
    else:
        logs = bodies.replay(deps | files, dest/"lean", lean, int(args.get("jobs", 1)))
        bodies.verify({k: logs[k] for k in deps}, base)
        reports = {k: logs[k] for k in files}
        (dest/"all-reports.json").write_bytes(canonical(logs))
    data = canonical(reports)
    (work/"count").write_bytes(memory_reports("verify", data))
    (work/"reports").write_bytes(data)


def inputs(folder):
    base, full = memory_dependencies(folder)
    raw = read(folder/"arm64"/"observations.json", 16 << 20, "bad observations")
    check(digest(raw) == bodies.OBSERVATIONS and len(full) == 809, "different trajectory")
    return base, full, json.loads(raw)["requests"]


def native(mode, *values):
    return bodies.run_checker("reconciliation/branch_tables", [mode], map(canonical, values))


def trials(mode, *values):
    data = (v if isinstance(v, bytes) else canonical(v) for v in values)
    return bodies.run_checker("reconciliation/branch_trials", [mode], data)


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
        from . import vector_sail
    else:
        import vector_sail
    generated = vector_sail.model(snapshot).decode()
    proposed = aligned(generated)
    check(digest(proposed.encode()) == CANDIDATE, "unexpected C candidate")
    models, sections, profiles = {}, {}, {}
    sources = (tokens.branch_inputs(old, "old"), tokens.branch_inputs(new, "new"),
               [generated], [proposed])
    for key, raw in zip(MODELS, sources, strict=True):
        c = len(raw) == 1
        profiles[key] = tokens.branch_profile(raw[0], c)
        section = tokens.branch_extract(raw, c)
        sections[key] = section
        models[key] = tokens.branch_project(section, c)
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
            answer = tokens.branch_project(sec, key in ("original", "candidate"))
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
    data = canonical(memory)
    count = memory_reports("verify", data).decode()
    _memory("dependency", data, paths=(count,))


def qualify(base, full, memory, extra, lean, args, path):
    # The dependency on MemoryCallsControls is a separate negative-control module.
    modules = full | memory | extra
    reach = bodies.closure(modules, LOCAL[-1])
    check(modules.keys() - reach.keys() == {"MemoryCallsControls"}, "unused proof source")
    folder = path/"proof"
    if args.trusted_objects:
        objects = args.trusted_objects.resolve(strict=True)
        memory_cache(full, objects)
        previous = json.loads(read(args.bundle/"all-reports.json", 8 << 20, "bad reports"))
        check(previous.keys() == full.keys(), "different prior module list")
        bodies.verify(previous, base)
        print("Reusing the 809 locally trusted objects. Rechecking both extensions.", flush=True)
        reports = memory_warm(lean, folder, memory, objects)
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
        reports = bodies.replay(modules, folder, lean, args.jobs)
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
    tops = json.loads(tokens.branch_routes("tops", configs))
    outcomes = [json.loads(trials("scenarios", [req])) for req in requests]
    events = []
    for body in bodies_in:
        try:
            proc = tokens.branch_parse("Hint_Branch", "function Hint_Branch hint = { "+body+" }", False)
            event = json.loads(tokens.branch_routes("hint", [["Hint_Branch", *proc]]))
        except ValueError:
            events.append(None)
        else:
            events.append(event)
    head = tokens.branch_signatures()["Hint_Branch"][1]+"\n{ "
    missing = rejects(lambda body: tokens.branch_parse("Hint_Branch", head+body+" }", True),
                      jump, (ValueError, KeyError))
    truncated = rejects(aligned, short)

    archive = None
    if os.environ.get("MAKOTO_TEST_CORRESPONDENCE"):
        root = Path(os.environ["MAKOTO_TEST_CORRESPONDENCE"])
        base, deps, req = inputs(root)
        bodies.verify(json.loads((root/"all-reports.json").read_bytes()), base)
        memory = root/"arm64"/"memory"
        ext = memory_extension((memory/"memory-calls.json").read_bytes(), deps)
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
    memory = memory_extension(read(arm/"memory/memory-calls.json",2<<20,"bad memory input"),full)
    prior = json.loads(read(arm/"memory/memory-reports.json",1<<20,"bad memory reports"))
    raw = read(arm/"branches.json",1<<20,"missing branch report")
    check(digest(raw)==BRANCHES,"changed branch report")
    report = json.loads(raw)
    verify_probe(report["probes"])
    extra = verify_models(report["models"])
    files = full|memory|extra
    reachable = bodies.closure(files,"BranchExecution")
    parents = dict(trajectory=dict.fromkeys(full), reports=dict.fromkeys(previous), sources=extra,
                   modules=dict.fromkeys(files), reachable=dict.fromkeys(reachable))
    bodies.run_checker("reconciliation/branch_tables",["replay"],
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
    memory = memory_extension(read(args.memory, 2 << 20, "bad memory extension"), full)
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
    if len(sys.argv) == 4 and sys.argv[1] == "--observe-memory":
        _MEMORY_TOOL = sys.argv[3]
        _observe_memory(Path(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "--observe-operands":
        _OPERAND_TOOL = sys.argv[3]
        _observe_operands(Path(sys.argv[2]))
    else:
        portable() if "--portable" in sys.argv else main()
