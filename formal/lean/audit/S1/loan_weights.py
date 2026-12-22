"""Check the merged scalar witness suffix on both observed and regenerated rows."""
from argparse import ArgumentParser
from copy import deepcopy
import gzip
from hashlib import sha256
import json
import os
import shutil
from pathlib import Path
import subprocess
import tempfile

import loan_counter as counter
import loan_counter_goals as claims
import loan_counter_rebase as rebase

machine, check, obs = rebase.machine, rebase.check, rebase.obs
HAND = ("LoanWeights", "LoanWeightsSound", "LoanWeightsChecked", "LoanWeightsControls", "LoanWeightsExecution")
TRACE = "d12f07e9155b748ad8611c7cb61df829aa361f76ddf3157375be0cdeff0f20af"
PIN = "4655f36978c8635791385b7c624527c541f34c06bf271c2144f0dff545948c51"


def observe(path, harness):
    """Run the pinned production observer on a disposable source copy."""
    check(obs.sha(harness) == obs.HARNESS, "changed native trace harness")
    traces = []
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for name, source in obs.SOURCES.items():
            dest = stage / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(path / dest.name, dest)
        shutil.copyfile(path / "Kamotsu.lock", stage / "Kamotsu.lock")
        for goal in obs.read(path / "arith.ofuda")["obligations"][16:]:
            raw = path / "arith.evidence" / obs.identity.file_key(goal["evidence"])
            result = stage / f"trace{len(traces)+1}.json"
            env = dict(os.environ, PATH=str(stage / "empty"), ELAN_HOME=str(stage / "absent"),
                       KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1", MAKOTO_AUDIT_PACKAGE=str(stage),
                       MAKOTO_AUDIT_GOAL=goal["id"], MAKOTO_AUDIT_EVIDENCE=str(raw),
                       MAKOTO_AUDIT_TRACE=str(result))
            p = subprocess.run([harness, "--ignored", "--exact", obs.mixed.dag.TEST],
                               cwd=stage, env=env, capture_output=True)
            check(p.returncode == 0, (p.stdout + p.stderr).decode()[-1600:])
            traces.append(json.loads(result.read_bytes()))
    check(obs.sha(harness) == obs.HARNESS, "trace harness changed while running")
    return traces


NS = "Makoto.S1.Bridge.LoanGoals.LoanWeights"



def header(*imports):
    return "\n".join(f"import {m}" for m in imports) + f"""

namespace {NS}
open Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open Makoto.S1.CoreVC.Native Makoto.S1.CoreVC.Native.Example
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 250000000
"""


def branch(i, trace):
    j = i + 17
    rows = [[[int(x) for x in r] for r in b] for b in trace["branches"]]
    host = ", ".join(f".invoke {c['cells']} {c['weights']} {c['columns']}" for c in trace["calls"])
    return header("LoanWeightsSound", "LoanRebaseSuffix", "LoanCounterClaims") + f"""
namespace Row{j}
def item := combined[{i}]
def observed : Signed := {rows}
def calls : List HostMatrixSource.Dispatch := [{host}]
def compact : Prepared := some (Goal{i}.goal.binders.length, Goal{i}.rows)

theorem host : issued (full item.1 observed) scalar{j}.weights = some calls := by
  decide +kernel

theorem run : ShortWire.verify 8192 (full item.1 observed) scalar{j}.weights = some () := by
  decide +kernel

theorem projected : check item.1 (full item.1 observed) scalar{j}.weights
    compact Goal{i}.input.kernelFuel = some () := by
  decide +kernel

theorem checked :
    Witness kernel scalar{j}.toExpected file{j} scalar{j}.weights observed calls Goal{i}.input item :=
  witness kernel (g := Goal{i}.goal) (q := compact)
    rfl (by decide +kernel) decoded{j} canonical{j} rfl (by decide +kernel)
    host run rfl Goal{i}.linked Goal{i}.ordered Goal{i}.regenerated (by decide +kernel) projected

end Row{j}
end {NS}
"""


def statistics(folder, g, old, entry, t, base):
    """Independently compare the projection with the first production lowering.
    No weights from the original scalar release enter this comparison.
    """
    identity = dict(base=base, id=g["id"], goal=g["digest"])
    # The observer's display-only expected.profile is hard-coded to /3.
    # Use the actual V4 certificate fields in both the replay and the proof.
    data = (folder / "arith.evidence" / obs.identity.file_key(entry["evidence"])).read_bytes()
    certificate = dict(identity, profile=obs.identity.PROFILE_4, translation="direct", weights=t["weights"])
    check(obs.canonical(certificate) == data and obs.tagged("evidence", data) == entry["evidence"],
          "changed certificate or weights")
    check(t["id"] == g["id"] and t["digest"] == g["digest"] and t["selector"] == "direct"
          and t["expected"] == dict(identity, profile="makoto-linear/3")
          and t["definitions"] == (folder / "definitions.txt").read_text()
          and t["kernel"] == old["kernel"], "different release or checker")
    slots = [isinstance(c, str) for c in g["carriers"]]
    binders = [[name, c if is_slot else "List MakotoPkg.m_main.T_Pair"]
               for name, c, is_slot in zip(g["binders"], g["carriers"], slots, strict=True)]
    goal = t["goal"]
    check(goal["binders"] == binders and goal["statement"] == t["statement"] == g["statement"]
          and len(goal["hyps"]) == len(g["hyps"]) and all(h in t["statement"] for h in goal["hyps"])
          and t["statement"].endswith(goal["claim"]), "changed statement")
    dag, = t["dags"]
    check(dag["goal"] == goal and dag["branches"] == t["branches"]
          and dag["included"] == ["∀" not in h for h in goal["hyps"]]
          and dag["columns"] == list(range(len(slots))), "changed direct translation")
    keep = [True] + slots
    rows = []
    for matrix, ws, call, reference in zip(t["branches"], t["weights"], t["calls"], old["branches"], strict=True):
        signed = [[obs.mixed.dag.integer(x) for x in r] for r in matrix]
        check(len(ws) == len(signed) and all(type(w) is int and 0 <= w < 2**63 for w in ws)
              and obs.mixed.core.matrix(signed, ws)[0] == call, "wrong signed host call")
        target = []
        erased = []
        for i, (r, w) in enumerate(zip(matrix, ws, strict=True)):
            extra = [int(x) for x, use in zip(r, keep, strict=True) if not use]
            live = [x for x, use in zip(r, keep, strict=True) if use]
            if any(extra):
                check(w == 0 and not any(map(int, live)), "active or mixed discarded row")
                erased.append(i)
            else:
                target.append(live)
        check(target == reference, "different order or scalar row")
        rows.append(dict(columns=len(keep), projected_columns=sum(keep), rows=len(matrix),
                         projected=len(target), dropped=erased, selected=sum(w != 0 for w in ws)))
    return dict(id=g["id"], goal=g["digest"], evidence=entry["evidence"], bytes=len(data),
                observer_profile=t["expected"]["profile"], file_profile=certificate["profile"],
                selector=t["selector"], branches=rows)


def mutations(args):
    bad = []
    for name, edit in [
        ("aggregate weight", lambda t: t["weights"][0].__setitem__(0, 1)),
        ("missing weight", lambda t: t["weights"][0].pop()),
        ("matrix", lambda t: t["branches"][0][1].__setitem__(0, "256")),
        ("column order", lambda t: t["dags"][0]["columns"].reverse()),
        ("premise", lambda t: t["dags"][0]["included"].__setitem__(1, True)),
        ("host cell", lambda t: t["calls"][0]["cells"].__setitem__(0, 1)),
        ("host weight", lambda t: t["calls"][0]["weights"].__setitem__(0, 0)),
        ("binder", lambda t: t["goal"]["binders"].reverse()),
        ("identity", lambda t: t["expected"].__setitem__("goal", "other")),
        ("checker", lambda t: t["kernel"].__setitem__("entry", 0)),
    ]:
        t = deepcopy(args[4])
        edit(t)
        try:
            statistics(*args[:4], t, args[5])
        except ValueError:
            bad.append(name)
        else:
            raise ValueError("accepted changed " + name)
    return bad


def independent():
    """Traverse the terms so importing the old proof cannot silently replace the new replay."""
    native = "Makoto.S1.CoreVC.Native.Example."
    merged = rebase.NS + "."
    need = [NS + ".witness", NS + ".project_checked", NS + ".accepted"]
    avoid = ["Makoto.S1.Bridge.LoanGoals.arithmetic", native + "CheckedMixed.replayed"]
    for i in range(8):
        goal = native + f"Goal{i}."
        need.extend([merged + f"decoded{17+i}", goal + "regenerated", NS + f".Row{17+i}.projected"])
        avoid.extend([goal + k for k in ("ws", "receipt", "decoded", "accepted", "certified")])
    avoid.extend(native + "CheckedMixed." + key for key in ("accepted", "entire", "all_inputs"))

    def names(xs):
        return ",\n      ".join("`" + name for name in xs)
    return """
set_option maxHeartbeats 100000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  for target in #[`Makoto.S1.Bridge.LoanGoals.LoanWeights.arithmetic,
                   `Makoto.S1.Bridge.LoanGoals.LoanWeights.safe] do
    let mut seen : NameSet := {}
    let mut todo := #[target]
    repeat
      let some n := todo.back? | break
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some decl := env.find? n | throwError "missing declaration {n}"
      for dep in decl.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
    for n in #[NEEDED] do
      unless seen.contains n do throwError "missing weight dependency {n}"
    for n in #[FORBIDDEN] do
      if seen.contains n then throwError "re-used scalar receipt {n}"
""".replace("NEEDED", names(need)).replace("FORBIDDEN", names(avoid))


def extension(bundle, combined, traces):
    release = counter.validate(combined)
    doc = obs.read(combined / "arith.ofuda")
    goals = obs.read(combined / "inventory.json")["goals"][16:]
    rows = []
    check(len(traces) == len(goals) == 8, "incomplete suffix")
    for i, (g, entry, t) in enumerate(zip(goals, doc["obligations"][16:], traces, strict=True)):
        old = obs.read(bundle / f"mixed/Count/trace{i}.json")
        args = combined, g, old, entry, t, doc["base"]
        rows.append(statistics(*args))
        if not i:
            refused = mutations(args)
    digest = sha256(obs.canonical(traces)).hexdigest()
    check(digest == TRACE, "different observer output")
    new = {n: (machine.HERE / f"{n}.lean").read_text() for n in HAND}
    new.update({f"LoanWeightsRow{i+17}": branch(i, t) for i, t in enumerate(traces)})
    keys = ["Rows.active", "aligned", "ordered", "invokes", "accepted", "project_checked", "witness",
            "Witness.scalar_valid", "Covers.valid", "Covers.execute", "rows", "scalar", "entire", "core", "all_inputs", "safe",
            "Verified.sound", "suffix", "arithmetic", "Controls.controls", *(f"Row{i}.checked" for i in range(17, 25))]
    audit = machine.scalar.verified.theorem_audit(sorted(new), [NS + "." + k for k in keys],
                                                 ["LoanWeightsExecution", "LoanWeightsControls"]) + independent()
    branches = [b for row in rows for b in row["branches"]]
    summary = dict(goals=len(rows), branches=len(branches), full=sum(b["rows"] for b in branches),
                   projected=sum(b["projected"] for b in branches), dropped=sum(len(b["dropped"]) for b in branches),
                   active=sum(b["selected"] for b in branches))
    return new, audit, dict(release=release, traces=digest, harness=obs.HARNESS, rows=rows, summary=summary,
                            refused=refused, kernel_refusals=12, kernel_erasure_control=1)


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def projection(bundle, combined, traces, prefix):
    owner = bundle / "ownership"
    new, audit, production = extension(bundle, combined, traces)
    suffix = rebase.extension(combined, owner, prefix)[0]
    goals, _ = claims.source(bundle, combined)
    parents = machine.parents(bundle)
    extras = dict(suffix, LoanCounterClaims=goals, LoanCounterGoals=(machine.HERE / "LoanCounterGoals.lean").read_text())
    check(not parents.keys() & extras.keys() and not new.keys() & (parents.keys() | extras.keys()),
          "ambiguous proof module")
    sources = machine.closure({**parents, **extras, **new}, ["LoanWeightsExecution", "LoanWeightsControls"])
    check(new.keys() <= sources.keys(), "orphaned weight proof")
    prior = {k: v for k, v in sources.items() if k not in new}
    inputs = dict(prior=machine.digests(prior), extension=machine.digests(new),
                  production=production, audit=sha256(audit.encode()).hexdigest())
    return prior, new, audit, inputs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True, help="prior S1 packet with mixed/ and ownership/")
    parser.add_argument("--combined", type=Path, required=True)
    parser.add_argument("--rebase-observed", type=Path, required=True, help="first 16 traces (rebase)")
    parser.add_argument("--observed", type=Path, required=True, help="last eight traces, output with --harness")
    parser.add_argument("--harness", type=Path, help="run the pinned production observer")
    parser.add_argument("--checked-dependencies", type=Path, action="append",
                        help="trust checked parent objects with matching regenerated sources")
    parser.add_argument("--emit", type=Path, help="also write reconstructed sources to a new directory")
    parser.add_argument("--objects", type=Path, help="also retain the new source and checked object pairs")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report", type=Path, help="write new evidence using Lean and leanchecker")
    mode.add_argument("--check-report", type=Path, help="offline report comparison, no Lean execution")
    args = parser.parse_args()
    check(not (args.check_report and (args.checked_dependencies or args.harness or args.objects)),
          "--check-report cannot use a harness or proof objects")
    check(not (args.report and args.report.exists()), "choose a fresh report path")
    check(not (args.objects and args.objects.exists()), "choose a fresh object directory")
    folder = args.combined.resolve()
    if args.harness:
        check(not args.observed.exists(), "choose a fresh trace archive path")
        counter.validate(folder)
        traces = observe(folder, args.harness.resolve())
    else:
        traces = read(args.observed)
    prior, new, audit, inputs = projection(args.bundle.resolve(), folder, traces, read(args.rebase_observed))
    print(len(prior), "parent modules,", len(new), "weight modules.", inputs["production"]["summary"], flush=True)
    if args.harness:
        with args.observed.open("xb") as stream:
            stream.write(gzip.compress(obs.canonical(traces), mtime=0))
    if args.emit:
        args.emit.mkdir()
        for name, code in {**prior, **new, "LoanWeightsAudit": audit}.items():
            dest = args.emit / machine.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(code)
    if args.check_report:
        raw = args.check_report.read_bytes()
        check(sha256(raw).hexdigest() == PIN, "different replay report")
        saved = json.loads(raw)
        check(rebase.summary(inputs, saved["replay"], saved["assumptions"]) == raw,
              "changed release, projection or proof")
        print("Matched proof, release, observations and report. No Lean execution in this mode.")
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="loan-weights-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(tree, args.checked_dependencies, prior)
            print("Using previously checked parent objects.", flush=True)
        else:
            machine.replay(tree, prior, args.jobs)
        replay = machine.replay(tree, new, args.jobs)
        assumptions = machine.execute(tree, ["--stdin"], audit)
        raw = rebase.summary(inputs, replay, assumptions)
        if args.objects:
            args.objects.mkdir()
            for name in new:
                for ext in ("lean", "olean"):
                    shutil.copyfile(tree / f"{name}.{ext}", args.objects / f"{name}.{ext}")
    with args.report.open("xb") as output:
        output.write(raw)
    print(assumptions[0], "Replay report", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
