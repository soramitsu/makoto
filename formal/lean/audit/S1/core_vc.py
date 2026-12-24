"""Kernel-check the heterogeneous scalar Core generator and live production examples."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile

import check
import core_vc_statements
import flow_terms
import production

HERE = Path(__file__).resolve().parent
MODULES = """Control Rules Soundness Generator FlowCore FlowTerms FlowTuple FlowGen FlowExec
FlowPath FlowJoin SchemaSyntax Schema FlowDecode CoreVC CoreVCGoals CoreVCValues
CoreVCStore CoreVCSteps CoreVCBlock CoreVCTable CoreVCRelease""".split()
NAMES = ["Bridge.Emit.merge_carried", "Bridge.Emit.merge_sound"] + [
    f"CoreVC.{name}" for name in (
        "literals", "translated", "plain_fit", "declared_value", "parameters", "write_sound",
        "check_sound", "action_sound", "block_sound", "postconditions", "procedure_sound",
        "table_sound", "exact_inventory", "unique", "changed", "sound", "from_bytes",
        "malformed", "Sample.projected", "Sample.matched", "Sample.all_valid",
        "Sample.checked", "Sample.edits", "Sample.clip_all", "Sample.offset_all",
        "Sample.substitute_claims", "Sample.statement_bytes", "Sample.from_statements",
        "Sample.transport", "Sample.via_statements",
    )
]
NAMES += [f"CoreVC.Sample.{kind}{i}" for i in range(8) for kind in ("literal", "aligned")]
CONTROLS = [
    ("Assert", b"n = x + 1", b"n = x + 2", 1, "main::clip#s9.assert.1",
     [99, 0, 1, 1, 101, 101, 0, 101, 0, 101]),
    ("Narrow", b"100", b"32768", 2, "main::clip#s10.overflow.1",
     [32768, 0, 1, 0, 0, 0, 32768, 32768, 0, 32768]),
    ("Over", b"<= 255", b"<= 256", 5, "main::offset#s3.overflow.1", [255, 1, 255, 1]),
]


def term(t, width):
    # The older u32 observer quotes only unsigned literals. Preserve a signed
    # literal exactly, distinct from unary Neg applied to a positive literal.
    match t:
        case ["int", str(n)] if re.fullmatch("-[1-9][0-9]*", n):
            return f"(.int ({n}))"
        case [op, a] if op in flow_terms.UNARY:
            return f"(.{op} {term(a, width)})"
        case [op, a, b] if op in flow_terms.BINARY:
            return f"(.{op} {term(a, width)} {term(b, width)})"
        case _:
            return flow_terms.term(t, width)


def goal(g):
    binders = []
    for name, ty in zip(g["binders"], g["carriers"], strict=True):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) or ty not in flow_terms.CARRIERS:
            raise ValueError("unexpected binder")
        binders.append(f"({flow_terms.quote(name)}, {flow_terms.CARRIERS[ty]})")
    width = len(binders)
    return "⟨" + ", ".join((
        flow_terms.quote(g["id"]), flow_terms.quote(g["class"]), flow_terms.items(binders),
        flow_terms.items(term(h, width) for h in g["hyps"]), term(g["claim"], width)
    )) + "⟩"


def inventory(info):
    rows = info["goals"]
    if type(info["rules"]) is not int or info["rules"] != 2:
        raise ValueError("expected rules 2")
    goals = flow_terms.items(goal(g) for g in rows)
    lines = flow_terms.items(flow_terms.items(map(flow_terms.quote, g["statement"].splitlines(True)))
                             for g in rows)
    return f"⟨2, {goals}, {lines}⟩"


def evidence(name, raw, info):
    base = "CoreVCRelease" if name == "Sample" else "CoreVCObserved"
    return f"""import {base}
namespace Makoto.S1.CoreVC.{name}
open Bridge NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
private def witness : J := {production.tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def prog : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
def observed : Inventory := {inventory(info)}
private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
theorem projected : CoreBytes.Projected bytes Schema.decode prog :=
  ⟨64,witness,encoded,by core_refl⟩
theorem matched : accepts prog 64 observed = true :=
  accepted_iff.mpr ⟨by core_refl,by decide +kernel⟩
"""


def validity(info):
    # Split declared Booleans before asking omega about linear arithmetic.
    # Every disjunct of Fits is used. No trace-selected branch is assumed.
    lines = ["theorem all_valid : Valid observed.goals := by", "  unfold observed"]
    for g in info["goals"]:
        bits = [i for i, c in enumerate(g["carriers"]) if c == "Bool"]
        if not 1 <= len(bits) <= 2:
            raise ValueError("unexpected number of Boolean binders")
        lines.extend(["  refine valid_cons ?_ ?_", "  · intro ρ fit facts"])
        for index, bit in enumerate(bits):
            lines.append(f"    all_goals rcases (show ρ {bit} = 0 ∨ ρ {bit} = 1 "
                         f"from fit{'.2' * index}.1) with b{index}|b{index}")
        names = ",".join(f"b{i}" for i in range(len(bits)))
        lines.extend([f"    all_goals simp [Holds,Term.holds,Term.val,{names}] at facts ⊢",
                      "    all_goals omega"])
    return "\n".join([*lines, "  simp [Valid]", ""])


ACCEPT = """

theorem checked : ∀ q, CoreBytes.Projected bytes Schema.decode q → Checked q 64 :=
  from_bytes projected matched all_valid

theorem edits :
    accepts prog 64 {observed with rules := 1} = false ∧
    accepts prog 64 {observed with goals := observed.goals.drop 1} = false ∧
    accepts prog 64 {observed with goals := observed.goals.reverse} = false ∧
    accepts prog 64 {observed with statements := []} = false := by
  exact ⟨changed matched (by decide +kernel),changed matched (by decide +kernel),
    changed matched (by decide +kernel),changed matched (by decide +kernel)⟩
"""


def negative(info, index, expected, values):
    row = info["goals"][index]
    if row["id"] != expected or len(row["binders"]) != len(values):
        raise ValueError(f"unexpected counterexample signature for {expected}")
    return f"""
private def bad : Goal := {goal(row)}
theorem false_goal : observed.goals[{index}]? = some bad ∧
    bad.id = {flow_terms.quote(expected)} ∧ ¬ bad.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have witness := ok (fun i => ({values} : List Int)[i]?.getD 0)
  simp [bad,Fits,FitsAt,Holds,Term.holds,Term.val] at witness

theorem rejected : bytes ≠ Sample.bytes ∧ ¬ Valid observed.goals ∧
    accepts prog 64 Sample.observed = false := by
  refine ⟨by decide +kernel,?_,changed matched (by decide +kernel)⟩
  intro valid
  exact false_goal.2.2 (valid _ (List.mem_of_getElem? false_goal.1))
"""


def observe(exe, work, source, kamotsu, controls):
    cases = [("Sample", source, None, None, [])]
    if controls:
        for name, before, after, row, error, values in CONTROLS:
            if source.count(before) != (4 if name == "Narrow" else 1):
                raise ValueError(f"changed source pattern for {name}")
            cases.append((name, source.replace(before, after), row, error, values))
    results = []
    for name, candidate, row, error, values in cases:
        raw, info = production.observe(exe, work, candidate, b"", flow=True, flow_count=8)
        if kamotsu is not None:
            production.verify_release(kamotsu, raw, info, sources=(candidate, b""),
                                      open_ids=[error] if error else [])
        code = evidence(name, raw, info)
        code += negative(info, row, error, values) if error else validity(info) + ACCEPT
        code += f"\nend Makoto.S1.CoreVC.{name}\n"
        module = "CoreVC" + (name if error else "Observed")
        (work / f"{module}.lean").write_text(code, encoding="utf-8")
        if not error:
            statements = core_vc_statements.generate(info, goal)
            (work / "CoreVCStatements.lean").write_text(statements, encoding="utf-8")
        record = {"module": module, "core": info["core"], "bytes": len(raw),
                  "obligations": [g["id"] for g in info["goals"]], "open": error}
        results.append(record)
        print(f"{name} checked production source, {len(raw)} bytes of Core, "
              f"{len(info['goals'])} goals, {info['core']}", flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--kamotsu", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    names = NAMES.copy()
    if args.controls:
        names += [f"CoreVC.{name}.{theorem}" for name, *_ in CONTROLS
                  for theorem in ("projected", "matched", "false_goal", "rejected", "fault")]
        names.append("CoreVC.unsound_program")
    if len(names) != len(set(names)):
        raise ValueError("duplicate audited conclusion")
    with tempfile.TemporaryDirectory(prefix="s1-corevc-") as tmp:
        work = Path(tmp)
        exe = production.observer(work, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        records = observe(exe, work, (HERE / "core_vc/main.mkt").read_bytes(),
                          args.kamotsu, args.controls)
        check.prepare(work, check.SUPPORT, MODULES, args.jobs)
        generated = [r["module"] for r in records] + ["CoreVCStatements"]
        extra = ["CoreVCExamples"] + (["CoreVCFaults"] if args.controls else [])
        for name in extra:
            shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
        generated.extend(extra)
        check.replay_group(work, generated, args.jobs)
        check.audit(work, ["AxiomCheck", *generated], names)
        if args.report:
            report = {"statement_digest": core_vc_statements.STATEMENTS,
                      "conclusions": names, "replayed": [*check.SUPPORT, *MODULES, *generated],
                      "native_checks": args.kamotsu is not None, "observations": records}
            args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
