"""Check the byte-level scalar verifier over the four archived receipt tables."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import corevc_archive as archive
import corevc_native as base
from production import flow_terms

VERIFIER = ("CoreVCNativeLower", "CoreVCNativeJobs", "CoreVCNativeVerifier",
            "CoreVCNativeBytes", "CoreVCNativeReader", "CoreVCNativeControls")
PIN = "1665a900ca1996ef3d8bdb317cba9abb71960caf1a31ba8a2dc45af66524d55b"
IMPORTS = "6593400258def54a6022c8ece36f121c8c1e9395ada47b1a4abe9c88436384d6"
MODES = {
    "minimum": ("Calls.Sample", ".ranked Calls.ranks", 4),
    "distance": ("Calls.Sample", ".ranked Calls.ranks", 8),
    "loop": ("Loop.Count", ".loops", 6),
    "rec": ("Calls.Rec.Climb", ".recursive Calls.Rec.ranks", 7),
}


def chunks(data):
    return "List.flatten " + str([list(data[i:i+96]) for i in range(0, len(data), 96)])


def receipt(data, digest):
    return "⟨" + base.mixed.digest(digest) + "," + str(list(data)) + "⟩"


def plan(i, g, trace, matrices, table):
    ids = [base.mixed.core.natural(j) for j, _ in trace["mixedSource"]["binders"]]
    fuel, budget = base.limits(trace)
    stop = "none"
    if len(matrices) == 1 and ((table in ("minimum", "distance") and i == 0) or g["claim"][0] == "or"):
        stop = "some " + str(len(matrices[0]))
    return f"⟨{base.ARR(map(str, ids))},32,{stop},{fuel},{budget}⟩"


def inputs(bundle, table):
    folder = bundle / "s1" / table
    root = folder / "locked/target/release"
    raw = (folder / "core.json").read_bytes()
    info = json.loads((folder / "inventory.json").read_bytes())
    ofuda = json.loads((root / "arith.ofuda").read_bytes())
    def payload(key):
        return (root / "arith.evidence" / key).read_bytes()
    identity = base.identity
    inv = {"definitions": base.production.DEFINITIONS,
           "statements": [(g["id"], g["statement"]) for g in info["goals"]]}
    count = identity.check(ofuda, inv, payload)
    if (count != MODES[table][2] or info["core"] != identity.tagged("core", raw)
            or info["core"] != ofuda["core"] or info["rules"] != 2
            or ofuda["toolchain"]["saniwa_profile"] != identity.PROFILE_4
            or ofuda["assumptions"] or any(r["axioms"] or r["depends_on"] for r in ofuda["obligations"])
            or ofuda["summary"] != {"assumed": 0, "open": 0, "proved": count, "total": count}):
        raise ValueError(f"invalid {table} release")
    payloads, plans = [], []
    for i, (goal, row) in enumerate(zip(info["goals"], ofuda["obligations"], strict=True)):
        data = payload(identity.file_key(row["evidence"]))
        trace = json.loads((folder / f"trace{i}.json").read_bytes())
        _, matrices = base.observed(trace, goal, ofuda, row, data)
        plans.append(plan(i, goal, trace, matrices, table))
        payloads.append(receipt(data, row["goal"]))
    lines = flow_terms.items(flow_terms.items(map(flow_terms.quote, g["statement"].splitlines(True)))
                            for g in info["goals"])
    return raw, lines, base.mixed.digest(ofuda["base"]), plans, payloads


def instance(bundle, table):
    ns, mode, count = MODES[table]
    raw, lines, origin, plans, payloads = inputs(bundle, table)
    parts = ["import CoreVCNativeReader", "import CoreVCNativeObserved"]
    parts.extend(f"import CoreVCNativeGoal{i}" for i in range(count))
    parts.append(f"""
namespace {base.NS}.Example.Verified
open Bridge Verify Windows NativeProof
open Makoto.S1.CoreVC.{ns}
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def octets : List UInt8 := {chunks(raw)}
def json : CoreJson.J := {base.production.tree(json.loads(raw))}
def chosen : Mode := {mode}
def statements : List (List String) := {lines}

theorem packed : packBytes octets = raw := by decide +kernel
theorem encoded : CoreBytes.encode 256 json = some raw := by decide +kernel
theorem decoded : Schema.decode json = some prog := by core_refl
""")
    series = "rfl"
    for i in range(count):
        parts.append(f"""
def proof{i} : Receipt := {payloads[i]}
def plan{i} : Plan := {plans[i]}
theorem translated{i} : Verify.compile plan{i} Goal{i}.goal = some Goal{i}.input := by core_refl
theorem replayed{i} : one kernel base Goal{i}.goal proof{i} plan{i} = true :=
  one_iff.mpr ⟨Goal{i}.input,translated{i},Goal{i}.accepted⟩
""")
    for i in reversed(range(count)):
        series = f"(Bool.and_eq_true _ _ |>.mpr ⟨replayed{i},{series}⟩)"
    receipts = base.ARR(f"proof{i}" for i in range(count))
    plans_list = base.ARR(f"plan{i}" for i in range(count))
    parts.append(f"""
def packet : Packet := ⟨octets,2,statements,{origin},{receipts}⟩
def proposal : Proposal := ⟨256,json,{plans_list}⟩
theorem checked : Verify.accepts kernel chosen 32 packet proposal = true := by
  refine verify_iff.mpr ⟨?_,prog,observed.goals,decoded,matched,?_⟩
  · change CoreBytes.encode 256 json = some (packBytes octets)
    rw [packed,encoded]
  · exact {series}

theorem parsed : Verify.parse 256 octets = some json := by core_refl
theorem accepts_packet : Verify.check kernel chosen 32 256 packet proposal.plans = true :=
  Verify.check_iff.mpr ⟨json,parsed,checked⟩

theorem correct : chosen.Checked prog 32 := by
  have seen : CoreBytes.Projected (packBytes octets) Schema.decode prog :=
    ⟨256,json,by rw [packed,encoded],decoded⟩
  exact Verify.execution accepts_packet seen

theorem stale : Verify.accepts kernel chosen 32 {{ packet with core := 0 :: octets }} proposal = false :=
  changed_core checked (by
    intro eq
    have len := congrArg List.length eq
    change octets.length = (0 :: octets).length at len
    simp at len)

theorem missing : Verify.accepts kernel chosen 32 {{ packet with receipts := packet.receipts.tail }}
    proposal = false := insufficient (by decide +kernel)

theorem no_lines (p : Proposal) :
    Verify.accepts kernel chosen 32 {{ packet with statements := [] }} p = false :=
  Verify.malformed checked (by decide +kernel) rfl

#print axioms checked
#print axioms parsed
#print axioms accepts_packet
#print axioms correct
#print axioms stale
#print axioms missing
#print axioms no_lines
end {base.NS}.Example.Verified
""")
    return "\n".join(parts)

def audit(modules=(), conclusions=(), imports=()):
    # Check theorem dependencies, including helper declarations not named
    # explicitly below. Require the expected end-to-end conclusions to exist.
    names = (*VERIFIER, "CoreVCNativePacket", *modules)
    targets = ("Verify.checked", "Example.Verified.accepts_packet", "Example.Verified.correct", *conclusions)
    return theorem_audit(names, tuple(base.NS+"."+name for name in targets),
                         ("CoreVCNativeControls", *imports, names[-1]))


def theorem_audit(names, targets, imports):
    return """import Lean
import TOPLEVEL
open Lean
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[MODULES] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[i]? | throwError "missing declarations for {mod}"
    let before := checked.size
    for decl in data.constants do
      match decl with
      | .axiomInfo a => throwError "unexpected assumption {a.name} in {mod}"
      | .thmInfo t =>
        for dep in ← collectAxioms t.name do
          unless allowed.contains dep do throwError "{t.name} depends on {dep}"
        checked := checked.push t.name
      | _ => pure ()
    if checked.size == before then throwError "no theorems in {mod}"
  for key in #[TARGETS] do
    unless checked.contains key do throwError "missing conclusion {key}"
  logInfo m!"Audited {checked.size} theorem declarations."
""".replace("TOPLEVEL", "\nimport ".join(imports)).replace("MODULES", ", ".join("`" + name for name in names)).replace(
        "TARGETS", ",\n               ".join("`" + name for name in targets))


AUDIT = audit()


def local(root, table, args, source=None):
    path = os.pathsep.join(str(root / key) for key in (table, archive.COMMON))
    proc = subprocess.run(["lean", "-j1", "-s131072", "-M6500", "-DwarningAsError=true", *args],
                          env=dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1"), cwd=root / table,
                          text=True, input=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError(f"failed {table}\n{proc.stdout[-2400:]}")
    return proc.stdout.strip()


def packet(root, bundle, table):
    folder = root / table
    code = instance(bundle, table)
    (folder / "CoreVCNativePacket.lean").write_text(code)
    logs = archive.replay(root, (table, "CoreVCNativePacket"))
    # Audit the complete transitive dependency set independently of the
    # interpreter run. No execution result is made available as a theorem.
    audit = local(root, table, ["--stdin"], AUDIT)
    exercise = base.HERE / "CoreVCNativeExercise.lean"
    shutil.copyfile(exercise, folder / exercise.name)
    result = local(root, table, ["--run", exercise.name])
    print(table, audit, result, flush=True)
    return dict(source=sha256(code.encode()).hexdigest(), reports=logs, audit=audit, result=result)


def append(root, bundle, jobs, prior):
    if prior != json.loads((bundle / "cold/direct.json").read_bytes()):
        raise ValueError("different archived direct replay")
    reports, sources = {}, {}
    for name in VERIFIER:
        rel = name + ".lean"
        raw = (base.HERE / rel).read_bytes()
        (root / archive.COMMON / rel).write_bytes(raw)
        sources[name] = sha256(raw).hexdigest()
        reports[name] = archive.replay(root, (archive.COMMON, name))
    sources["CoreVCNativeExercise"] = sha256((base.HERE / "CoreVCNativeExercise.lean").read_bytes()).hexdigest()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        cases = {table: pool.submit(packet, root, bundle, table) for table in MODES}
        results = {table: case.result() for table, case in cases.items()}
    return dict(imports=len(prior["sources"]), reports=reports, sources=sources, cases=results)


def offline(bundle, report):
    """Check source and packet bytes against the recorded replay without Lean."""
    raw = report.read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("different verifier report")
    info = json.loads(raw)
    direct = (bundle / "cold/direct.json").read_bytes()
    if sha256(direct).hexdigest() != IMPORTS:
        raise ValueError("different original direct replay")
    with tempfile.TemporaryDirectory(prefix="verify-identity-") as tmp:
        _, files = archive.plan(bundle, Path(tmp).resolve())
        current = {"/".join(key): sha256(path.read_bytes()).hexdigest() for key, path in files.items()}
    if info["imports"] != len(current) or current != json.loads(direct)["sources"]:
        raise ValueError("different proof imports")
    sources = {key: sha256((base.HERE / (key + ".lean")).read_bytes()).hexdigest()
               for key in (*VERIFIER, "CoreVCNativeExercise")}
    if info["sources"] != sources:
        raise ValueError("different verifier or exercise")
    for table in MODES:
        if info["cases"][table]["source"] != sha256(instance(bundle, table).encode()).hexdigest():
            raise ValueError("different " + table + " packet")
    print("Checked the archived report, proof sources and four packet bindings without Lean.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--report", type=Path)
    output.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    bundle = args.bundle.resolve(strict=True)
    if args.check_report:
        offline(bundle, args.check_report)
        return
    version = (base.core_vc.check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    with tempfile.TemporaryDirectory(prefix="verify-direct-") as tmp:
        root = Path(tmp).resolve()
        previous = archive.check(root, bundle, args.jobs)
        info = append(root, bundle, args.jobs, previous)
    if args.report:
        with args.report.open("x") as f:
            json.dump(info, f, indent=2, sort_keys=True)
            f.write("\n")
    print("Checked four scalar tables from Core and direct evidence bytes.")


if __name__ == "__main__":
    main()
