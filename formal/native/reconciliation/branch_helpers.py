#!/usr/bin/env python3
"""Qualify the pinned ARM branch helpers and check the branch-type mismatch."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import branch_project as project, branch_probe, decode_bodies as bodies, memory_calls
else:
    import branch_project as project
    import branch_probe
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


def render(models):
    lines = ["import BranchHelper", "namespace NiuePay.BranchHelper",
             "set_option maxRecDepth 65536", "set_option maxHeartbeats 100000000"]
    for key in MODELS:
        m = models[key]
        fmt = lambda x: str(x).lower()
        rows = [f"⟨{t},{n},{fmt(b)}⟩" for t, n, b in m["table"]]
        lines += [f"def {key} : Model := ⟨[", "  "+",\n  ".join(rows),
                  f"],{fmt(m['hint'])},{fmt(m['reset'])}⟩",
                  f"theorem {key}Valid : Valid {key} := by decide +kernel",
                  f"#print axioms {key}Valid"]
    for name, statement in (("archived", "prior = original"),
                            ("adjusted", "recent = candidate"),
                            ("mismatch", "original ≠ recent")):
        lines += [f"theorem {name} : {statement} := by decide +kernel", f"#print axioms {name}"]
    return "\n".join(lines+["end NiuePay.BranchHelper", ""])


def observe(old, new, snapshot):
    if __package__:
        from . import hidden_dispatch
    else:
        import hidden_dispatch
    generated = hidden_dispatch.model(snapshot).decode()
    proposed = branch_probe.aligned(generated)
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
    check(set(models) == set(MODELS), "missing version")
    check(models["prior"] == models["original"] and models["recent"] == models["candidate"],
          "branch translation changed")
    for key in MODELS:
        expected = key in ("recent", "candidate")
        m = models[key]
        check(m["hint"] is expected and m["reset"] is expected, "wrong branch writes")
        check(set(m) == {"table", "hint", "reset"}, "unknown model fields")
        check(len(m["table"]) == 64 and m["table"] == models["original"]["table"], "address table")
        for i, (top, width, sign) in enumerate(m["table"]):
            check(type(top) is int and type(width) is int and type(sign) is bool, "invalid address row")
            bit = 31 if i & 4 else 55 if i & 2 else 63
            signed = bit < 63 and (i < 32 or bool(i & 8)) and bool(i & 1)
            check((top, width, sign) == (bit, bit+1, signed), "incorrect address extension")
    return {key: render(models) if key == "BranchObserved" else
            read(HERE/(key+".lean"), 1 << 20, "bad helper source").decode() for key in LOCAL}


def verify_probe(results):
    check(set(results) == {"snapshot", "aligned"}, "both probes required")
    for key, sha, init, final, mask, diff in (
        ("snapshot", ORIGINAL, 0, 0, 0x1000003f, 633),
        ("aligned", CANDIDATE, 9, 5, 0, 0)):
        check(results[key] == dict(cases=1308, taken=633, initial=init, prefix_kind=final,
                                   prefix_mask=mask, reset=True, different=diff, sha256=sha),
              "unexpected C probe "+key)


def verify_reports(reports):
    check(set(reports) == set(LOCAL), "changed report modules")
    names = ("computed plain project sequence",
             "priorValid recentValid originalValid candidateValid archived adjusted mismatch",
             "entry disagreement finalKinds repaired lastEvent pcEq issuedNormal retired covered",
             "chosen one bound transfer retail afterReset combined")
    for key, expected in zip(LOCAL, names, strict=True):
        lines = reports[key].splitlines()
        check(len(lines) == len(expected.split()), "unexpected replay output "+key)
        for name in expected.split():
            start = "'NiuePay.BranchHelper."+name+"' "
            check(any(start+tail in lines for tail in (
                "does not depend on any axioms", "depends on axioms: [propext]",
                "depends on axioms: [propext, Quot.sound]",
                "depends on axioms: [propext, Classical.choice, Quot.sound]")), "missing theorem "+name)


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
        reports = bodies.trajectory.kernel.replay(modules, folder, lean, args.jobs,
                                                  stack=262144, progress=bodies.trajectory.progress)
        bodies.verify({key: reports[key] for key in full}, base)
    ext = {key: reports[key] for key in extra}
    verify_extension(ext, {key: reports[key] for key in memory})
    if args.controls:
        false_identity(folder, lean, objects)
    return ext


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("old", "new", "snapshot", "bundle", "runtime", "gmp", "lean-bin", "out"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    p.add_argument("--controls", action="store_true")
    p.add_argument("--memory", type=Path, required=True, help="pinned memory-calls.json")
    p.add_argument("--trusted-objects", type=Path, help="already checked local 809-module cache")
    args = p.parse_args()
    lean = args.lean_bin.resolve(strict=True)
    check(subprocess.check_output([lean/"lean", "--version"], text=True).startswith(
        "Lean (version 4.30.0,"), "requires Lean 4.30.0")
    base, full, requests = inputs(args.bundle)
    models, sections, pins = observe(args.old, args.new, args.snapshot)
    extra = verify_models(models)
    controls = negative(sections, models) if args.controls else []
    memory = memory_calls.extension(read(args.memory, 2 << 20, "bad memory extension"), full)
    with TemporaryDirectory(prefix="arm-branch-") as temp:
        path = Path(temp).resolve()
        probes = branch_probe.probe(requests, full["SailPiece00"], args.snapshot, args.runtime,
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
    main()
