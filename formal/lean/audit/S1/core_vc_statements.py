"""Check the literal released types, then instantiate each at the raw binder valuation."""
from hashlib import sha256
import json

import flow_terms

# Exact ordered statement bytes of core_vc/main.mkt, before interpolation as Lean.
STATEMENTS = "3626cade1a45e87c00e01258f4113fc959021a943ba7bd6f6aa1c5a22899aaca"

HEADER = """import CoreVCObserved
namespace Makoto.S1.CoreVC.Sample
open Bridge Windows
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem bit (x : Int) (h : x = 0 ∨ x = 1) :
    ∃ b : Bool, x = if b then 1 else 0 := by
  rcases h with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

private theorem truth (P : Prop) [Decidable P] :
    ((if P then (1 : Int) else 0) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

private theorem encodedEq (b : Bool) (P : Prop) [Decidable P] :
    ((if b then (1 : Int) else 0) = (if P then 1 else 0)) ↔ b = decide P := by
  cases b <;> by_cases h : P <;> simp [h]

"""


def row(g, pos, quote_goal):
    slots = range(len(g["carriers"]))
    bits = [i for i in slots if g["carriers"][i] == "Bool"]
    if not bits:
        raise ValueError("expected a Boolean declaration in each reviewed statement")
    arguments = " ".join(f"b{i}" if i in bits else f"(ρ {i})" for i in slots)
    facts = " ".join(f"facts{'.2' * j}.1" for j in range(len(g["hyps"])))
    names = ",".join(f"hb{i}" for i in bits)
    # Only the literal proof invokes arithmetic. The transport proof must
    # apply its argument to every typed value and every original premise.
    lines = [
        f"def Statement{pos} : Prop := {g['statement']}", "",
        f"theorem literal{pos} : Statement{pos} := by",
        f"  unfold Statement{pos}",
        "  intro " + " ".join(f"arg{i}" for i in slots),
        "  intros",
        *(f"  all_goals cases arg{i}" for i in bits),
        "  all_goals simp at * <;> omega", "",
        f"theorem aligned{pos} (proof : Statement{pos}) : ({quote_goal(g)} : Goal).valid := by",
        "  intro ρ fit facts",
        *(f"  obtain ⟨b{i},hb{i}⟩ := bit (ρ {i}) fit{'.2' * j}.1"
          for j, i in enumerate(bits)),
        f"  simp only [Holds,List.forall_mem_cons,Term.holds,Term.val,truth,encodedEq,{names}] "
        "at facts ⊢",
        f"  exact proof {arguments}", f"    {facts}", "",
    ]
    return "\n".join(lines)


def generate(info, quote_goal):
    rows = info["goals"]
    statements = [g["statement"] for g in rows]
    raw = json.dumps(statements, ensure_ascii=False, separators=(",", ":")).encode()
    if len(rows) != 8 or sha256(raw).hexdigest() != STATEMENTS:
        raise ValueError("review changed release statements before inserting them into Lean")
    indices = range(len(rows))
    # Joining large Strings by reduction is expensive. Preserve and compare
    # every line ending in the same representation used by Goal.lines.
    literal_text = flow_terms.items(
        flow_terms.items(map(flow_terms.quote, s.splitlines(keepends=True))) for s in statements
    )
    declarations = "\n".join(row(g, i, quote_goal) for i, g in enumerate(rows))
    binders = " ".join(f"(s{i} : Statement{i})" for i in indices)
    steps = "\n".join(f"  refine valid_cons (aligned{i} s{i}) ?_" for i in indices)
    params = " ".join(f"s{i}" for i in indices)
    values = " ".join(f"literal{i}" for i in indices)
    return HEADER + declarations + f"""
theorem statement_bytes : observed.statements = {literal_text} := by core_refl

theorem from_statements {binders} : Valid observed.goals := by
  unfold observed
{steps}
  simp [Valid]

theorem transport {binders} :
    ∀ q, CoreBytes.Projected bytes Schema.decode q → Checked q 64 :=
  from_bytes projected matched (from_statements {params})

theorem via_statements : ∀ q, CoreBytes.Projected bytes Schema.decode q → Checked q 64 :=
  transport {values}

#print axioms via_statements
end Makoto.S1.CoreVC.Sample
"""
