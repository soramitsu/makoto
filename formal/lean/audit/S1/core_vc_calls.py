"""Check arbitrary acyclic mixed-width calls and a production three-procedure table."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import check
import core_vc
import core_vc_statements
import flow_terms
import production

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "core_vc_calls" / "main.mkt"
BASE = "Makoto.S1.CoreVC.Calls"
STATEMENTS = "5d06cf13cbd574381e6afcfcd3347cf254d4a7493f0226205c9af9661a4014ad"
MODULES = core_vc.MODULES + ["CoreVCCall" + s for s in (
    "s", "Args", "Return", "Step", "Block", "Table", "Stable",
)]
EDITS = {
    "Strict": (b"x as int <= y", b"x as int < y", "main::distance#s5.precondition.1",
               1, [0, 0, 0, 0]),
    "Flip": (b"b - a", b"a - b", "main::gap#s5.postcondition.1",
             7, [0, 1, 0, 0, 0, 1, 1, 1, -1]),
}
GENERAL = """
substituted_scope arguments admitted_args subst_scope contract requires_hold
after_scope after_return invoke_sound step_sound block_sound accepted_iff exact_inventory
complete procedure_sound checkPre_iff stack execute_extends stable sound from_bytes
""".split()

HEADER = f"""import CoreVCCallStable

namespace {BASE}
def ranks : Rank
  | 5 => 2
  | 7 => 1
  | _ => 0
end {BASE}
"""


def witness(name, raw, info):
    imports = HEADER if name == "Distance" else "import CoreVCCallObserved\n"
    return imports + f"""
namespace {BASE}.{name}
open Bridge Windows NativeProof.CoreJson
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def witness : J := {production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def prog : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
def observed : Inventory := {core_vc.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
theorem projected : CoreBytes.Projected raw Schema.decode prog :=
  ⟨64,witness,encoded,by core_refl⟩
theorem matched : accepts prog ranks 32 observed = true :=
  accepted_iff.mpr ⟨by core_refl,by decide +kernel⟩
end {BASE}.{name}
"""


def integers(g, i):
    if not g["carriers"] or set(g["carriers"]) != {"Int"}:
        raise ValueError("review changed integer binders")
    args = " ".join(f"(ρ {j})" for j in range(len(g["carriers"])))
    facts = " ".join(f"facts{'.2' * j}.1" for j in range(len(g["hyps"])))
    return f"""
def Statement{i} : Prop := {g['statement']}

theorem literal{i} : Statement{i} := by
  unfold Statement{i}
  intros
  omega

theorem aligned{i} (proof : Statement{i}) : ({core_vc.goal(g)} : Goal).valid := by
  intro ρ _ facts
  simp only [Holds,List.forall_mem_cons,Term.holds,Term.val,truth] at facts ⊢
  exact proof {args} {facts}
"""


def statements(info):
    rows = info["goals"]
    text = [g["statement"] for g in rows]
    if len(rows) != 8 or sha256(production.canonical(text)).hexdigest() != STATEMENTS:
        raise ValueError("review changed printed statements before inserting them into Lean")
    lines = flow_terms.items(
        flow_terms.items(map(flow_terms.quote, s.splitlines(keepends=True))) for s in text
    )
    prefix = core_vc_statements.HEADER.replace("CoreVCObserved", "CoreVCCallObserved").replace(
        "CoreVC.Sample", "CoreVC.Calls.Distance")
    declarations = "\n".join(
        core_vc_statements.row(g, i, core_vc.goal) if "Bool" in g["carriers"] else integers(g, i)
        for i, g in enumerate(rows)
    )
    params = " ".join(f"(s{i} : Statement{i})" for i in range(len(rows)))
    steps = "\n".join(f"  refine valid_cons (aligned{i} s{i}) ?_" for i in range(len(rows)))
    values = " ".join(f"literal{i}" for i in range(len(rows)))
    return prefix + declarations + f"""
theorem statement_bytes : observed.statements = {lines} := by core_refl

theorem from_statements {params} : Valid observed.goals := by
  unfold observed
{steps}
  simp [Valid]

theorem checked : ∀ q, CoreBytes.Projected raw Schema.decode q → Checked q ranks 32 :=
  from_bytes projected matched (from_statements {values})

#print axioms checked
end {BASE}.Distance
"""


def refusal(name, info, error, index, values):
    row = info["goals"][index]
    if row["id"] != error or len(row["binders"]) != len(values):
        raise ValueError(f"wrong counterexample signature for {error}")
    return f"""
namespace {BASE}.{name}
open Bridge
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def bad : Goal := {core_vc.goal(row)}

theorem false_goal : observed.goals[{index}]? = some bad ∧
    bad.id = {flow_terms.quote(error)} ∧ ¬ bad.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have witness := ok (fun i => ({values} : List Int)[i]?.getD 0)
  simp [bad,Fits,FitsAt,Holds,Term.holds,Term.val] at witness

theorem rejected : raw ≠ Distance.raw ∧ ¬ Valid observed.goals ∧
    accepts prog ranks 32 Distance.observed = false := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro valid
    exact false_goal.2.2 (valid _ (List.mem_of_getElem? false_goal.1))
  · apply Bool.eq_false_iff.mpr
    intro same
    have h := (exact_inventory matched).2.1.symm.trans (exact_inventory same).2.1
    exact (show observed.goals ≠ Distance.observed.goals by decide +kernel) (Option.some.inj h)

end {BASE}.{name}
"""


def observe(exe, work, tool):
    src = SOURCE.read_bytes()
    records = []
    generated = []
    for name in ("Distance", *EDITS):
        error = None
        body = src
        if name in EDITS:
            before, after, error, index, values = EDITS[name]
            if src.count(before) != 1:
                raise ValueError(f"review changed source control for {name}")
            body = src.replace(before, after)
        raw, info = production.observe(exe, work, body, b"", flow=True, flow_count=8)
        print(f"{name} observed {len(raw)} Core bytes and 8 goals, {info['core']}", flush=True)
        if tool:
            production.verify_release(tool, raw, info, sources=(body, b""),
                                      open_ids=[error] if error else [])
        source = witness(name, raw, info)
        if error:
            source += refusal(name, info, error, index, values)
        else:
            text = statements(info)
            (work / "CoreVCCallStatements.lean").write_text(text, encoding="utf-8")
        module = "CoreVCCall" + (name if error else "Observed")
        generated.append(module)
        (work / f"{module}.lean").write_text(source, encoding="utf-8")
        records.append({"name": name, "core": info["core"], "bytes": len(raw),
                        "goals": [(g["id"], g["digest"]) for g in info["goals"]], "open": error})
    return records, [*generated, "CoreVCCallStatements"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, choices=range(1, 6), default=1)
    parser.add_argument("--kamotsu", type=Path, help="also check native release, lock and refusals")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not lean.startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    names = [*GENERAL, *EXAMPLES]
    for name in ("Distance", *EDITS):
        names.extend(f"{name}.{key}" for key in ("projected", "matched"))
    for name in EDITS:
        names.extend(f"{name}.{key}" for key in ("false_goal", "rejected"))
    names.extend(f"Distance.{kind}{i}" for i in range(8) for kind in ("literal", "aligned"))
    names = [f"CoreVC.Calls.{name}" for name in names]
    if len(names) != len(set(names)):
        raise ValueError("duplicate conclusion")
    with TemporaryDirectory(prefix="s1-call-vc-") as tmp:
        work = Path(tmp)
        tool = None
        digest = None
        if args.kamotsu:
            tool = work / "kamotsu"
            shutil.copyfile(args.kamotsu.resolve(strict=True), tool)
            tool.chmod(0o555)
            digest = sha256(tool.read_bytes()).hexdigest()
            print(f"Frozen kamotsu sha256 {digest}", flush=True)
        exe = production.observer(work, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        records, generated = observe(exe, work, tool)
        extra = ["CoreVCCallExample", "CoreVCCallControls"]
        for name in extra:
            shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
        check.prepare(work, check.SUPPORT, MODULES, args.jobs)
        check.replay_group(work, [*generated, *extra], args.jobs)
        check.audit(work, ["AxiomCheck", *extra], names)
        if tool and sha256(tool.read_bytes()).hexdigest() != digest:
            raise ValueError("compiler changed during audit")
        if args.report:
            report = {"lean": lean, "compiler_sha256": digest, "native_checks": tool is not None,
                      "statement_digest": STATEMENTS, "observations": records,
                      "conclusions": names, "replayed": [*check.SUPPORT, *MODULES, *generated, *extra]}
            args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


EXAMPLES = """
byte_frame body_correct Distance.statement_bytes Distance.from_statements Distance.checked
Distance.sorted Distance.range Distance.exact_distance Distance.links Distance.budgets
Strict.failure Strict.unsound Flip.failure Flip.unsound
""".split()


if __name__ == "__main__":
    main()
