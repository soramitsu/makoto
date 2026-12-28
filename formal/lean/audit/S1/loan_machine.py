"""Reconstruct and replay the combined scalar/borrowed call proof."""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

import corevc_mixed as scalar

HERE = scalar.HERE
sys.path.insert(0, str(HERE / "nested_loan"))
import borrow_certificate_link as loans


def check(condition, why):
    if not condition:
        raise ValueError(why)


def historical_digest(relative, revision, expected, supplied=None):
    """Measure the archived producer's bytes without executing historical code."""
    source = os.environ.get("S1_HISTORICAL_SOURCE")
    if supplied is None and source:
        supplied = Path(source) / relative
    if supplied is not None:
        check(supplied.is_file() and not supplied.is_symlink(), f"expected a regular file at {supplied}")
        data = supplied.read_bytes()
    else:
        spec = f"{revision}:{relative}"
        try:
            data = subprocess.check_output(["git", "--no-replace-objects", "show", spec],
                                           cwd=HERE, stderr=subprocess.PIPE)
        except (OSError, subprocess.CalledProcessError):
            raise SystemExit(f"missing historical source {spec}, supply S1_HISTORICAL_SOURCE")
    measured = sha256(data).hexdigest()
    check(measured == expected, "changed historical driver " + relative)
    return measured


def parents(bundle):
    sources = {}

    def merge(name, data):
        check(sources.setdefault(name, data) == data, f"conflicting module {name}")

    mixed = bundle / "mixed"
    with tempfile.TemporaryDirectory() as tmp:
        _, files, schedule = scalar.create(Path(tmp), mixed)
        prior = (mixed / "report.json").read_bytes()
        check(sha256(prior).hexdigest() == scalar.PIN, "different mixed release")
        report = json.loads(prior)
        rebuilt = scalar.summary(scalar.source_hashes(files), schedule, scalar.inputs(mixed),
                                 report["reports"], report["audits"], report["controls"])
        check(scalar.canonical(rebuilt) == prior, "mixed source or evidence changed")
        for (scope, name), path in files.items():
            if scope in (scalar.COMMON, "Count"):
                merge(name, path.read_text())
    owner = bundle / "ownership"
    cases, imports = loans.prior(owner)
    stages, names = loans.generate_stages(owner, cases)
    loans.closed(stages, imports)
    loans.check_report(owner, owner / "certificate-link", cases, stages, names, False)
    for group in (*imports, *stages.values()):
        for name, data in group.items():
            merge(name, data)
    return sources


def closure(all_sources, roots):
    result = {}

    def visit(name):
        if name in result:
            return
        check(name in all_sources, f"missing source {name}")
        result[name] = all_sources[name]
        for dep in scalar.imports(all_sources[name]):
            visit(dep)

    for name in roots:
        visit(name)
    return result


def replay(tree, sources, jobs):
    env = dict(os.environ, LEAN_PATH=str(tree.resolve()), LEAN_NUM_THREADS="1")
    graph = TopologicalSorter()
    for name, source in sorted(sources.items()):
        graph.add(name, *(d for d in scalar.imports(source) if d in sources))
        dest = tree / loans.proof.file(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x", encoding="utf-8") as stream:
            stream.write(source)

    def verify(name):
        rel = loans.proof.file(name)
        flags = ["-j1", "-s131072", "-M6800", "-DwarningAsError=true"]
        print("Checking", name, flush=True)
        lines = []
        for cmd in (["lean", *flags, "-o", rel[:-5] + ".olean", rel], ["leanchecker", name]):
            p = subprocess.run(cmd, cwd=tree, env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            check(p.returncode == 0, f"failed {name}\n{p.stdout[-3500:]}")
            lines.extend(p.stdout.splitlines())
        check((tree / rel).read_text() == sources[name], "changed source " + name)
        return lines

    graph.prepare()
    outputs = {}
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                running[pool.submit(verify, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                name = running.pop(task)
                outputs[name] = task.result()
                graph.done(name)
    return outputs


CORE = "3ccffc87b14d80d8529a237f25858b3a644da7b092ea5135c38595f0479812b0"
OFUDA = "35c35f1bc144552d3ea4722601af915b59219e39b6af71853532ba6cf6adf057"


def merged_source(folder):
    raw = (folder / "core.json").read_bytes()
    ledger = (folder / "arith.ofuda").read_bytes()
    check(sha256(raw).hexdigest() == CORE and sha256(ledger).hexdigest() == OFUDA,
          "changed combined release")
    doc = json.loads(ledger)
    check(doc["core"] == scalar.base.identity.tagged("core", raw) and len(doc["obligations"]) == 24,
          "changed combined projection or goal list")
    witnesses = {}
    for goal in doc["obligations"]:
        name = scalar.base.identity.file_key(goal["evidence"])
        data = (folder / "arith.evidence" / name).read_bytes()
        check(goal["evidence"] == scalar.base.identity.tagged("evidence", data),
              "changed merged evidence")
        witnesses[name] = sha256(data).hexdigest()
    check(sorted(witnesses) == sorted(x.name for x in (folder / "arith.evidence").iterdir()),
          "extra evidence file")
    lean = f"""import LoanMachineCore
import CoreVCMixedProgram

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open NativeProof Windows
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def json : CoreJson.J := {scalar.base.production.tree(json.loads(raw))}
def merged : Schema.Program := (Schema.decode json).getD ⟨"",[],[],[],[],[],[],[],none⟩

theorem encoded : CoreBytes.encode 256 json = some raw := by decide +kernel
theorem decoded : Schema.decode json = some merged := by core_refl
theorem projected : CoreBytes.Projected raw Schema.decode merged := ⟨256,json,encoded,decoded⟩

def fg := (scalar true merged).get (by core_refl)

theorem linked : Corresponds merged CoreVC.Native.Example.CheckedMixed.prog := by
  exact ⟨by core_refl,by core_refl,fg,by core_refl,by core_refl⟩

#print axioms projected
#print axioms linked
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
"""
    origins = ("main.mkt", "main.spec.mkt", "Kamotsu.toml", "Kamotsu.lock", "definitions.txt",
               "inventory.json", "hosts.json")
    files = {name: sha256((folder / name).read_bytes()).hexdigest() for name in origins}
    return lean, dict(core=CORE, ofuda=OFUDA, files=witnesses, origins=files)


NEW = ("Stage", "Stack", "Memory", "Effect", "", "Total", "Dispatch", "Release",
       "Core", "Source", "Site", "Targets", "Count", "Rows", "Combined", "Projected",
       "Schedule", "Reached", "Nonempty", "Overwrite", "Suspend")
MODULES = tuple("LoanMachine" + name for name in NEW)
PREFIX = "Makoto.S1.Loans.Nested.Borrow.Joint."
TARGETS = ("prepare", "Prepared.resume", "balance", "advance", "lift", "Prefix.project",
           "Finishes.agree", "total", "Total.every", "Total.terminal", "Total.bounded", "main",
           "procedure", "Dispatch.released", "Dispatch.count_all", "Dispatch.indices",
           "Combined.refusals", "Combined.projected", "Combined.linked", "Combined.executed",
           "Combined.reached", "Combined.final_dispatch", "Combined.production", "Combined.single_core",
           "Total.realizes", "Total.schedules", "Combined.first", "Combined.nonempty", "Combined.complete",
           "Combined.noninterference", "Combined.every_overwrite", "Combined.whole_root", "Combined.empty",
           "Combined.steps", "Combined.exits", "Combined.physical", "Combined.physical_exit")


def digests(sources):
    return {name: sha256(data.encode()).hexdigest() for name, data in sources.items()}


def extension(prior, combined):
    generated, release = merged_source(combined)
    source = {name: (generated if name == "LoanMachineSource" else
                     (HERE / f"{name}.lean").read_text()) for name in MODULES}
    check(not prior.keys() & source.keys(), "collision with prior release")
    exercise = (HERE / "LoanMachineExercise.lean").read_text()
    all_sources = {**prior, **source, "LoanMachineExercise": exercise}
    used = closure(all_sources, ("LoanMachineSuspend", "LoanMachineExercise", "AxiomCheck"))
    check(used.keys() == all_sources.keys(), "wrong extension closure")
    audit = scalar.verified.theorem_audit(MODULES, [PREFIX + t for t in TARGETS],
                                          ["LoanMachineSuspend"])
    return source, exercise, audit, release


def load_dependencies(tree, roots, prior):
    for name, text in prior.items():
        rel = loans.proof.file(name)
        matches = [r / rel for r in roots if (r / rel).is_file()]
        check(matches and all(p.read_text() == text for p in matches),
              "changed or missing checked parent source " + name)
        obj = matches[0].with_suffix(".olean")
        check(obj.is_file(), "missing checked parent object " + name)
        dst = tree / rel
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_text(text)
        dst.with_suffix(".olean").symlink_to(obj.resolve())


def execute(tree, args, stdin=None):
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    p = subprocess.run(["lean", "-j1", "-s131072", "-M6800", "-DwarningAsError=true", *args],
                       cwd=tree, env=env, input=stdin, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    check(p.returncode == 0, f"failed {args}\n{p.stdout[-3500:]}")
    return p.stdout.splitlines()


def summarize(inputs, outputs):
    check(set(outputs["replay"]) == set(MODULES), "incomplete module replay")
    check(all(all("sorryAx" not in line and "error:" not in line for line in lines)
              for lines in outputs["replay"].values()), "invalid checker output")
    check(len(outputs["assumptions"]) == 1 and outputs["assumptions"][0].startswith("Audited ") and
          outputs["assumptions"][0].endswith(" theorem declarations."), "wrong assumption audit")
    wanted = ["4785 scalar transitions, 266 dispatches, peak suspended frames 2."] * 3 + [
        "255 positive bytes produced the exact array and predecessor.",
        *(f"Private count({n}) reached {n} physical steps and one final dispatch." for n in (0, 1, 2, 9, 255)),
        "10 altered controls refused."]
    check(outputs["vm"] == wanted, "unexpected VM output")
    return scalar.canonical(dict(inputs=inputs, outputs=outputs))


PIN = "e67e4cb4aa266560e743b165f7e11a16706355bbfe185f990c339b05b8332178"


def mutations(folder):
    reference = merged_source(folder)
    with tempfile.TemporaryDirectory(prefix="loan-refusal-") as tmp:
        root = Path(tmp) / "release"
        shutil.copytree(folder, root, ignore=shutil.ignore_patterns("arith"))
        witnesses = sorted((root / "arith.evidence").iterdir())
        check(len(witnesses) == 24, "expected one file per mixed obligation")
        for path in [root / "arith.ofuda", root / "core.json", *witnesses]:
            before = path.read_bytes()
            path.write_bytes(before + b" ")
            try:
                merged_source(root)
            except ValueError:
                print("Changed file rejected", path.name)
            else:
                raise ValueError("accepted altered " + path.name)
            path.write_bytes(before)
        extra = root / "arith.evidence/extra"
        extra.write_bytes(b"extra")
        try:
            merged_source(root)
        except ValueError:
            print("Additional evidence rejected")
        else:
            raise ValueError("accepted extra evidence")
        extra.unlink()
        check(merged_source(root) == reference, "restoration mismatch")
        print("Verified 27 release mutations and restored input.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True, help="prior S1 evidence including mixed and ownership")
    parser.add_argument("--combined", type=Path, required=True, help="combined native release directory")
    parser.add_argument("--checked-dependencies", type=Path, action="append", default=[],
                        help="trust previously checked .olean files with matching regenerated sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report", type=Path)
    mode.add_argument("--check-report", type=Path)
    parser.add_argument("--dependency-report", type=Path, help="save a separate parent ledger on a cold run")
    parser.add_argument("--mutations", action="store_true", help="exercise changed release files on a private copy")
    parser.add_argument("--emit", type=Path, help="write the reconstructed Lean sources to a fresh directory")
    args = parser.parse_args()
    check(not args.dependency_report or (args.report and not args.dependency_report.exists()),
          "--dependency-report needs --report and a new file")
    check(not args.checked_dependencies or (args.report and not args.dependency_report),
          "cached dependencies are only for replay without a fresh dependency report")
    prior = closure(parents(args.bundle.resolve()), ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    source, exercise, audit, release = extension(prior, args.combined.resolve())
    inputs = dict(prior=digests(prior), extension=digests(source),
                  extra=digests(dict(exercise=exercise, audit=audit)), release=release)
    print("Matched", len(prior), "parent sources and", len(source), "new proof modules.", flush=True)
    if args.mutations:
        mutations(args.combined.resolve())
    if args.emit:
        args.emit.mkdir()
        for name, src in {**prior, **source, "LoanMachineExercise": exercise}.items():
            dst = args.emit / loans.proof.file(name)
            dst.parent.mkdir(exist_ok=True, parents=True)
            dst.write_text(src)
    if args.check_report:
        raw = args.check_report.read_bytes()
        check(sha256(raw).hexdigest() == PIN, "different replay ledger")
        check(summarize(inputs, json.loads(raw)["outputs"]) == raw, "changed proof or release")
        print("Matched the recorded evidence. No Lean execution in this mode.")
        return
    check(not args.report.exists(), "choose a fresh output file")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="loan-machine-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked_dependencies:
            load_dependencies(tree, args.checked_dependencies, prior)
            print("Using previously checked parent objects.", flush=True)
        else:
            reports = replay(tree, prior, args.jobs)
            if args.dependency_report:
                data = scalar.canonical(dict(inputs=inputs["prior"], reports=reports))
                with args.dependency_report.open("xb") as stream:
                    stream.write(data)
                print("Fresh parent replay", sha256(data).hexdigest(), flush=True)
        proofs = replay(tree, source, args.jobs)
        assumptions = execute(tree, ["--stdin"], audit)
        (tree / "LoanMachineExercise.lean").write_text(exercise)
        vm = execute(tree, ["--run", "LoanMachineExercise.lean", str(args.combined.resolve() / "core.json")])
        print(*assumptions, *vm, sep="\n")
        outputs = dict(version=version, replay=proofs, assumptions=assumptions, vm=vm)
        data = summarize(inputs, outputs)
        with args.report.open("xb") as stream:
            stream.write(data)
        print("Replayed", len(proofs), "proof modules.", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
