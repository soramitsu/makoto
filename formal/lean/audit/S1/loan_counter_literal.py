"""Reintroduce every dropped premise in the exact published propositions."""
import json
from pathlib import Path
import sys

from loan_counter_goals import expand, counter, check


def proof(j, goal):
    term, _, _ = expand(goal)
    n = j+17
    slots = []
    for name,ty in zip(goal["binders"], goal["carriers"], strict=True):
        if ty == "Int":
            slots.append(name)
        elif ty == "Bool":
            slots.append(f"if {name} then 1 else 0")
        else:
            check(type(ty) is list,"unrecognized binder")
            slots.append("0")
    # The numeric interpretation assigns arbitrary zeroes to the unused
    # pair slots. They have already been excluded from every surviving term.
    pattern = "\n".join(f"    | {i} => {a}" for i,a in enumerate(slots))
    item = f"item{n}"
    return f"""
def {item} : Expanded := (show Expanded × List Nat from {term}).1

theorem match{n} : combined[{j}].1 = {item} := rfl

def literal{n} : Prop := {goal['statement']}

theorem holds{n} (ok : Valid {item}) : literal{n} := by
  unfold literal{n}
  intro {' '.join(goal['binders'])} {' '.join('h'+str(i+1) for i in range(len(goal['hyps'])))}
  let ρ : Env := fun i => match i with
{pattern}
    | _ => 0
  have fits : typed {item}.binders ρ := by
    apply sufficient
    simp [{item},Fits,ρ]
    <;> split <;> simp
  have inputs : Holds ({item}.hyps.filterMap id) ρ := by
    clear ok fits
    simp only [{item},List.filterMap_cons,List.filterMap_nil,id_eq,cons,nil,Term.holds,Term.val,ρ]
    <;> simp_all
  have h := ok ρ fits inputs
  simpa [{item},Term.holds,Term.val,ρ] using h
"""


def generate(folder):
    counter.validate(folder)
    goals=json.loads((folder/"inventory.json").read_bytes())["goals"][16:]
    check(len(goals)==8,"wrong count")
    text = """import LoanCounterClaims
import BorrowClaims

namespace Makoto.S1.Bridge.LoanGoals.Literal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def Fits (ρ : Env) : Nat → List Slot → Prop
  | _,[] => True
  | i,(_,ty)::ds => (ty = some .bool → ρ i = 0 ∨ ρ i = 1) ∧ Fits ρ (i+1) ds

private theorem covered {ρ : Env} {ds : List Slot} {i : Nat} (h : Fits ρ i ds) :
    ∀ j name, ds[j]? = some (name,some .bool) → ρ (i+j) = 0 ∨ ρ (i+j) = 1 := by
  induction ds generalizing i with
  | nil => simp
  | cons b ds ih =>
    obtain ⟨name,ty⟩ := b
    simp only [Fits] at h
    rintro (_|j) a seen
    · have eq : (name,ty) = (a,some Carrier.bool) := Option.some.inj seen
      exact h.1 (congrArg Prod.snd eq)
    · rw [← Nat.add_assoc,Nat.add_right_comm]
      exact ih h.2 j a seen

private theorem sufficient {ρ : Env} {ds : List Slot} (h : Fits ρ 0 ds) : typed ds ρ := by
  simpa [typed] using covered h

private theorem cons {a : Term} {ts : List Term} {ρ : Env} :
    Holds (a::ts) ρ ↔ a.holds ρ ∧ Holds ts ρ := by simp [Holds]

private theorem nil {ρ : Env} : Holds [] ρ ↔ True := by simp [Holds]
"""
    text += "".join(proof(i,g) for i,g in enumerate(goals))
    text += "\ndef Published := " + " ∧ ".join(f"literal{j}" for j in range(17,25)) + "\n"
    text += """
theorem from_receipts (valid : ∀ item ∈ combined, Valid item.1) : Published := by
  refine ⟨""" + ", ".join(f"holds{j} ?_" for j in range(17,25)) + """⟩
""" + "".join(f"  · exact valid combined[{j}] (List.getElem_mem ..)\n" for j in range(8))
    return text + """
#print axioms from_receipts
end Makoto.S1.Bridge.LoanGoals.Literal
"""


if __name__ == "__main__":
    print(generate(Path(sys.argv[1])),end="")
