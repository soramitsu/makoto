"""Prove exact input domains, endpoints and i8 negation on a second Core release."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

import check
import core_vc
import flow_terms
import production

HERE = Path(__file__).resolve().parent
STATEMENTS = "01075e274ec75f4825cca3e186f391edf8fb801d0a7e60af115047225f6a6da2"
NAMES = [f"CoreVC.Widths.{name}" for name in (
    "projected", "matched", "statement_bytes", "all_valid", "from_statements", "checked",
    "bounds", "declarations", "all_inputs", "extremes", "neg_domain", "negated", "minimum",
)]
NAMES += [f"CoreVC.Widths.{kind}{i}" for i in range(13) for kind in ("literal", "aligned")]


def transfer(g, pos):
    if not g["carriers"] or set(g["carriers"]) != {"Int"}:
        raise ValueError("expected all-integer declarations")
    args = " ".join(f"(ρ {i})" for i in range(len(g["carriers"])))
    facts = " ".join(f"facts{'.2' * j}.1" for j in range(len(g["hyps"])))
    if pos < 11:
        # Preserve the explicit application even when simplifying the
        # identity conclusion would close it by reflexivity.
        targets = "facts"
        application = f"(truth (ρ 0 = ρ 0)).mpr (proof {args} {facts})"
    else:
        targets = "facts ⊢"
        application = f"proof {args} {facts}"
    return f"""
def Statement{pos} : Prop := {g['statement']}

theorem literal{pos} : Statement{pos} := by
  unfold Statement{pos}
  intros
  omega

theorem aligned{pos} (proof : Statement{pos}) : ({core_vc.goal(g)} : Goal).valid := by
  intro ρ _ facts
  simp only [Holds,List.forall_mem_cons,Term.holds,Term.val,truth] at {targets}
  exact {application}
"""


def witness(raw, info):
    rows = info["goals"]
    statements = [g["statement"] for g in rows]
    text = json.dumps(statements, ensure_ascii=False, separators=(",", ":")).encode()
    if len(rows) != 13 or sha256(text).hexdigest() != STATEMENTS:
        raise ValueError("review changed width statement types")
    lines = flow_terms.items(
        flow_terms.items(map(flow_terms.quote, s.splitlines(keepends=True))) for s in statements
    )
    start = core_vc.evidence("Sample", raw, info).replace(
        "namespace Makoto.S1.CoreVC.Sample", "namespace Makoto.S1.CoreVC.Widths", 1
    )
    aligned = "".join(transfer(g, i) for i, g in enumerate(rows))
    binders = " ".join(f"(s{i} : Statement{i})" for i in range(len(rows)))
    values = " ".join(f"literal{i}" for i in range(len(rows)))
    steps = "\n".join(f"  refine valid_cons (aligned{i} s{i}) ?_" for i in range(len(rows)))
    return start + f"""
private theorem truth (P : Prop) [Decidable P] :
    ((if P then (1 : Int) else 0) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

theorem statement_bytes : observed.statements = {lines} := by core_refl

theorem all_valid : Valid observed.goals := by
  unfold observed
  flow_valid
{aligned}
theorem from_statements {binders} : Valid observed.goals := by
  unfold observed
{steps}
  simp [Valid]

theorem checked : ∀ q, CoreBytes.Projected bytes Schema.decode q → Checked q 64 :=
  from_bytes projected matched (from_statements {values})

#print axioms checked
end Makoto.S1.CoreVC.Widths
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--kamotsu", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if len(NAMES) != len(set(NAMES)):
        raise ValueError("duplicate audited conclusion")
    with tempfile.TemporaryDirectory(prefix="s1-widths-") as tmp:
        work = Path(tmp)
        exe = production.observer(work, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        src = (HERE / "core_vc/widths.mkt").read_bytes()
        raw, info = production.observe(exe, work, src, b"", flow=True, flow_count=13)
        if args.kamotsu is not None:
            production.verify_release(args.kamotsu, raw, info, sources=(src, b""))
        print(f"Width package contains {len(raw)} bytes of Core, {info['core']}", flush=True)
        (work / "CoreVCWidthData.lean").write_text(witness(raw, info), encoding="utf-8")
        check.prepare(work, check.SUPPORT, core_vc.MODULES, args.jobs)
        check.replay(work, "CoreVCWidthData")
        check.prepare(work, [], ["CoreVCWidths"], args.jobs)
        check.audit(work, ["AxiomCheck", "CoreVCWidths"], NAMES)
        if args.report:
            report = {"replayed": [*check.SUPPORT, *core_vc.MODULES,
                                   "CoreVCWidthData", "CoreVCWidths"],
                      "conclusions": NAMES, "statement_digest": STATEMENTS,
                      "native_checks": args.kamotsu is not None, "core": info["core"],
                      "bytes": len(raw), "obligations": [g["id"] for g in info["goals"]]}
            args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
