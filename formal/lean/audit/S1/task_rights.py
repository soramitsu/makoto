"""Prove handle transfer, scheduler progress and bounded worker termination."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import check
import production

HERE = Path(__file__).resolve().parent
DIGEST = "sha256:3173a5f3edda42b5c8fd0e5aa31833ed114dcd1cf89ea943fdd7a05d999072bb"
DEFINITIONS = "58714b8f8fff48d86c9a76e15e46209aa7ed9ee91fad86225a9e76f558d51b11"
INVENTORY = "7c9d6ba0b12190875b0d140832b85eabe796d87f34227cb33fc14a08d6210960"


def fixture(raw):
    return f"""import TaskExtract
import Schema

namespace Makoto.S1.TaskProgram.Fixture
open NativeProof.CoreJson Windows Tasks
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def witness : J := {production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})

private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private def decoded : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
private theorem projected : CoreBytes.Projected raw Schema.decode decoded :=
  ⟨64, witness, encoded, by core_refl⟩

private theorem checked : extract decoded = some ⟨7,0⟩ := by core_refl

theorem accepted : ∃ p, CoreBytes.Projected raw Schema.decode p ∧ extract p = some ⟨7,0⟩ :=
  ⟨decoded,projected,checked⟩

theorem meaning {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p) :
    extract p = some ⟨7,0⟩ := by
  cases seen.unique projected
  exact checked

theorem execution {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p)
    {{out : State Frame Nat Fault}} (run : Interprets p out) :
    properties ⟨7,0⟩ out :=
  checked_execution (meaning seen) run

theorem result {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p)
    {{v : Nat}} (run : Interprets p (.exit v)) : v = 0 ∨ v = 7 :=
  checked_result (meaning seen) run

end Makoto.S1.TaskProgram.Fixture
"""


def package(tool, source, definitions, raw, info, work, *, reject=False):
    """Run cold verifier and locked rebuild with the fixture's two capabilities."""
    env = {**os.environ, "PATH": str(work / "empty"), "ELAN_HOME": str(work / "absent"),
           "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}
    policy = work / "policy.toml"
    policy.write_text('[capabilities]\nallow = ["alloc", "thread"]\n', encoding="utf-8")

    def run(pkg, *args, status=0):
        proc = subprocess.run([tool, "--message-format", "json", *args], cwd=pkg,
                              input=b"", capture_output=True, env=env)
        if proc.returncode != status:
            raise RuntimeError(f"kamotsu {args}: {(proc.stdout + proc.stderr)[-1300:]!r}")
        return [json.loads(line) for line in proc.stdout.splitlines()]

    def only(records, kind):
        row, = [r for r in records if r["kind"] == kind]
        return row

    goal, = info["goals"]
    statements = {"definitions": definitions, "statements": [(goal["id"], goal["statement"])]}
    previous = None
    for mode in (["wrong"] if reject else ["ordinary", "locked"]):
        pkg = work / mode
        (pkg / "src").mkdir(parents=True)
        (pkg / "Kamotsu.toml").write_bytes(
            (HERE / "fixture/Kamotsu.toml").read_bytes() + b"\nthread = true\nalloc = true\n")
        (pkg / "src/main.mkt").write_bytes(source)
        (pkg / "src/main.spec.mkt").write_bytes(b"")
        flags = []
        if previous:
            (pkg / "Kamotsu.lock").write_bytes(previous["Kamotsu.lock"])
            flags = ["--locked"]
        records = run(pkg, "build", "--release", "--unreviewed", *flags, status=int(reject))
        cache = only(records, "witness-cache")
        if (cache["searches"] != 1 or cache["replays"] != int(not reject)
                or cache["cache_hits"] or cache["rejected"] or cache["profile"] != production.PROFILE_4):
            raise ValueError(f"unexpected search or replay counts in {mode}")
        if reject:
            errors = [r for r in records if r["kind"] == "diagnostic" and r["severity"] == "error"]
            if ([r["code"] for r in errors] != ["K0201", "K0301"]
                    or errors[0]["message"].split("`")[1] != goal["id"]
                    or any(r["kind"] == "release" for r in records) or (pkg / "target/release").exists()):
                raise ValueError("worker regression did not leave the postcondition open")
            print("False worker postcondition refused by the native release gate.", flush=True)
            return
        built = only(records, "release")
        directory, binary, cert = production.release_files(pkg, "arith", built)
        ofuda = json.loads(cert.read_bytes())
        obligation, = ofuda["obligations"]
        if (built["obligations"] != 1 or built["reviewed"] is not False
                or ofuda["toolchain"]["saniwa_profile"] != production.PROFILE_4
                or ofuda["toolchain"]["ukehi_rules"] != info["rules"]
                or ofuda["core"] != info["core"] or ofuda["core"] != production.tagged("core", raw)
                or ofuda["package_policy"]["verdict"] != "pass" or ofuda["assumptions"] != []
                or ofuda["summary"] != {"assumed": 0, "open": 0, "proved": 1, "total": 1}
                or obligation["axioms"] or obligation["depends_on"]
                or (obligation["id"], obligation["class"], obligation["goal"])
                   != (goal["id"], goal["class"], goal["digest"])):
            raise ValueError("released worker goal differs from the observed inventory")
        production.check_receipts(ofuda, statements,
                                  lambda key: (cert.with_suffix(".evidence") / key).read_bytes())
        verified = only(run(pkg, "verify", cert, binary, "--unreviewed", "--policy", policy), "verify")
        if (verified["outcome"] != "accepted" or verified["reviewed"] is not False
                or not (verified["ofuda"] == built["ofuda"] == production.tagged("ofuda", cert.read_bytes()))
                or not (verified["artifact"] == built["artifact"] == ofuda["artifact"]["digest"]
                        == production.tagged("artifact", binary.read_bytes()))):
            raise ValueError("verifier did not accept the worker release bytes")
        current = production.snapshot(pkg, directory)
        if previous is not None and current != previous:
            raise ValueError("locked rebuild changed release bytes or lock")
        previous = current
    print("Verified worker receipt, native release and identical locked rebuild.", flush=True)


# Source controls independently regenerated by the compiler. No data from
# these runs is used to define the Lean scheduler or proof rules.
EDITS = [
    ("Detached", b"Ok(t) => task_join(t)", b"Ok(t) => { task_detach(t); 7 }",
     "de8923ce6b595f17255c2a99eec6c2c30088cf4352c03504605103008b69471b", "none"),
    ("Wrong", b"== 7 { 7 }", b"== 7 { 8 }",
     "9b1c7e594101a26456e61934ecb650f4aca9dc139dab58841506f884907a7c56", "none"),
    ("Fallback", b"Err(_) => 0", b"Err(_) => 4",
     "985e83da2daba29b679802be4d1f2483b6667bd3a0469d591ad0ee504b8a3193", "some ⟨7,4⟩"),
]


def variants(cases):
    out = ["""import TaskFixture
import TaskOutcomes
import TaskWorkerBound

namespace Makoto.S1.TaskProgram
open NativeProof.CoreJson Windows Tasks
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

theorem Fixture.terminates {p : Schema.Program} (seen : CoreBytes.Projected Fixture.raw Schema.decode p) :
    Finishes p (fun v => v = 0 ∨ v = 7) 11 :=
  checked_termination (Fixture.meaning seen)

theorem Fixture.both {p : Schema.Program} (seen : CoreBytes.Projected Fixture.raw Schema.decode p)
    (v : Nat) : Interprets p (.exit v) ↔ v = 0 ∨ v = 7 :=
  outcomes (Fixture.meaning seen) v

theorem Fixture.worker_post {p : Schema.Program} (seen : CoreBytes.Projected Fixture.raw Schema.decode p)
    {plan : Plan} (projected : extract p = some plan) : (plan.value : Int) = 7 := by
  cases Option.some.inj (projected.symm.trans (Fixture.meaning seen))
  rfl
"""]
    for name, raw, expected in cases:
        out.append(f"""
namespace {name}
private def witness : J := {production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private def decoded : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
private theorem projected : CoreBytes.Projected raw Schema.decode decoded :=
  ⟨64, witness, encoded, by core_refl⟩
private theorem shape : extract decoded = {expected} := by core_refl

theorem changed : (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, CoreBytes.Projected raw Schema.decode p → extract p = {expected} := by
  refine ⟨⟨decoded,projected⟩,?_⟩
  intro p seen
  cases seen.unique projected
  exact shape
end {name}
""")
    out.append("""
theorem Fallback.terminates {p : Schema.Program}
    (seen : CoreBytes.Projected Fallback.raw Schema.decode p) :
    Finishes p (fun v => v = 4 ∨ v = 7) 11 :=
  checked_termination (Fallback.changed.2 _ seen)

theorem Fallback.outcomes_changed {p : Schema.Program}
    (seen : CoreBytes.Projected Fallback.raw Schema.decode p) (v : Nat) :
    Interprets p (.exit v) ↔ v = 4 ∨ v = 7 :=
  outcomes (Fallback.changed.2 _ seen) v

end Makoto.S1.TaskProgram
""")
    return "\n".join(out)


SUPPORT = ["CoreJson", "CoreBytes", "AxiomCheck"]
MODULES = """Control Rules Soundness Generator Tasks Stacks SchemaSyntax Schema
TaskRights TaskRegistry TaskInterleaving TaskProgress TaskBudget TaskTermination TaskChains TaskDiscipline
TaskControls TaskStacks TaskProgram TaskExtract TaskOutcomes TaskWorkerBound""".split()
NAMES = ["Tasks.Rights." + name for name in """
Holds.at_live Present.bound Present.resume Good.freshTask Good.freshCell Good.transfer
Good.restrict Holds.resume Holds.keep Good.resume Good.consume Good.finish Good.reap
Good.free Good.write Good.allocate Good.spawn Good.handles Good.fire start preserve
typed unowned escape Good.leaf blocked_host progress soundness Waits.higher Chain.higher
acyclic ready_or_waits dependency Route.goals Discipline.goals Discipline.policy
Discipline.complete Controls.obligations Controls.local_rules Controls.responds
Controls.arbitrary_depth Controls.reverse_edge Controls.forged_stalls Controls.silent_stalls
Controls.duplicate Controls.reused Controls.shared Controls.exclusive Controls.destroy_shared
""".split()]
NAMES += ["Tasks.Bound." + name for name in """
outside inside push erase initialCost fire decreases terminates reaches
""".split()]
NAMES += ["Stacks.responsive", "Stacks.scheduled_progress"]
NAMES += ["TaskProgram." + name for name in """
goals compatible entry discipline execution result checked_execution checked_result
popLe runLe costs bounded checked_termination
refused joined outcomes Fixture.accepted Fixture.meaning Fixture.execution Fixture.result
Fixture.both Fixture.worker_post Detached.changed Wrong.changed Fallback.changed
Fixture.terminates Fallback.terminates Fallback.outcomes_changed
""".split()]


def inputs(work, release, kamotsu):
    exe = production.observer(work, HERE / "production.rs", release,
                              extra_crates=("makoto_core", "serde_json"))
    source = (HERE / "task/main.mkt").read_bytes()

    def observe(src):
        # The intrinsic Result enum produces declarations in the definitions block.
        (work / "main.mkt").write_bytes(src)
        (work / "main.spec.mkt").write_bytes(b"")
        subprocess.run([exe, work, work, "--aggregate"], check=True)
        definitions = (work / "definitions.txt").read_bytes()
        if sha256(definitions).hexdigest() != DEFINITIONS:
            raise ValueError("changed worker package declarations")
        raw = (work / "core.json").read_bytes()
        inventory = (work / "inventory.json").read_bytes()
        info = json.loads(inventory)
        if (info["rules"] != 2 or production.canonical(json.loads(raw)) != raw
                or production.tagged("core", raw) != info["core"]):
            raise ValueError("worker Core identity or rule version mismatch")
        goal, = info["goals"]
        production.verified_statements(definitions.decode(), [(goal["id"], goal["digest"], goal["statement"])])
        return raw, info, definitions.decode(), sha256(production.canonical(info)).hexdigest()

    raw, info, definitions, inventory = observe(source)
    if info["core"] != DIGEST or inventory != INVENTORY:
        raise ValueError("changed worker Core or original worker proof obligation")
    print(f"Observed {len(raw)} bytes, {info['core']}, one rules-2 worker postcondition.", flush=True)
    if kamotsu:
        package(kamotsu, source, definitions, raw, info, work)
    controls = []
    for name, old, new, digest, expected in EDITS:
        if source.count(old) != 1:
            raise ValueError(f"source control {name} is stale")
        changed = source.replace(old, new)
        data, record, declarations, _ = observe(changed)
        if record["core"] != "sha256:" + digest:
            raise ValueError(f"changed Core for {name}")
        if name == "Wrong":
            goal, = record["goals"]
            if (goal["id"] != info["goals"][0]["id"] or goal["claim"] != ["eq", ["int", "8"], ["int", "7"]]
                    or goal["statement"] != "(8 : Int) = (7 : Int)" or goal["hyps"] or goal["binders"]):
                raise ValueError("false postcondition control did not produce the expected contradiction")
            if kamotsu:
                package(kamotsu, changed, declarations, data, record, work, reject=True)
        elif record["goals"] != info["goals"]:
            raise ValueError(f"unexpected change to the worker goal for {name}")
        controls.append((name, data, expected))
    return fixture(raw), variants(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="build the Rust observer libraries optimized")
    parser.add_argument("--jobs", type=int, default=1, help="parallel independent Lean modules")
    parser.add_argument("--kamotsu", type=Path, help="run release, verification, locked rebuild and refusal")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    tool = args.kamotsu.resolve(strict=True) if args.kamotsu else None
    if len(NAMES) != len(set(NAMES)):
        raise ValueError("duplicate task proof conclusion")
    with tempfile.TemporaryDirectory(prefix="s1-task-rights-") as tmp:
        directory = Path(tmp)
        original, changed = inputs(directory, args.release, tool)
        check.prepare(directory, SUPPORT, MODULES, args.jobs)
        for module, source in (("TaskFixture", original), ("TaskVariants", changed)):
            (directory / f"{module}.lean").write_text(source, encoding="utf-8")
            check.replay(directory, module)
        check.audit(directory, ["AxiomCheck", "TaskControls", "TaskVariants"], NAMES)


if __name__ == "__main__":
    main()
