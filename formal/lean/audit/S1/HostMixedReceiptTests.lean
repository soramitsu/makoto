import HostMixedReceiptValues

/-! Compare computed values using complete trees when establishing equality.
    A failed computation or an exhausted comparison is never a disequality. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

def matchesTree : Nat → Image → Image → Bool
  | 0, _, _ => false
  | n+1, .node l xs, .node m ys =>
    decide (l = m ∧ xs.length = ys.length) &&
      (xs.zip ys).all fun pair => matchesTree n pair.1 pair.2

theorem matched {n : Nat} {x y : Image} (ok : matchesTree n x y = true) : x = y := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    cases x with | node l xs =>
    cases y with | node m ys =>
    simp only [matchesTree,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,len⟩,all⟩ := ok
    congr 1
    induction xs generalizing ys with
    | nil => simpa using len.symm
    | cons x xs rec =>
      cases ys with
      | nil => simp at len
      | cons y ys =>
        simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
        rw [ih all.1,rec ys all.2 (Nat.succ.inj len)]

def separated : Image → Image → Bool
  | .node l xs, .node m ys => decide (l ≠ m ∨ xs.length ≠ ys.length)

theorem different {x y : Image} (ok : separated x y = true) : x ≠ y := by
  intro eq
  subst y
  cases x
  simp [separated] at ok

def testValue (x y : Image) (w : Bool) : Raw.Full.Goal.Op → Bool
  | .eq => if w then matchesTree 64 x y else separated x y
  | .ne => if w then separated x y else matchesTree 64 x y
  | .lt => decide (x.num < y.num) == w
  | .le => decide (x.num ≤ y.num) == w
  | .gt => decide (x.num > y.num) == w
  | .ge => decide (x.num ≥ y.num) == w
  | _ => false

def atom (s : Store) (a b : Term) (w : Bool) (op : Raw.Full.Goal.Op) : Bool :=
  decide (a = b ∧ ((op = .eq ∧ w = true) ∨ (op = .ne ∧ w = false))) ||
    (read s a).any fun x => (read s b).any fun y => testValue x y w op

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Store}

theorem tested (known : Known s ρ) {a b : Term} {w : Bool} {op : Raw.Full.Goal.Op}
    (ok : atom s a b w op = true) :
    (Term.bin op a b).holds p ρ ↔ w = true := by
  simp only [atom,Bool.or_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  rcases ok with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨x,h,y,k,yes⟩
  · simp
  · simp
  have av := evaluated (p := p) known h
  have bv := evaluated (p := p) known k
  cases op <;> cases w <;> simp [testValue,av,bv] at yes ⊢ <;>
    first | exact matched yes | exact different yes | exact yes

end Receipts.Consequences

#print axioms Receipts.Consequences.matched
#print axioms Receipts.Consequences.different
#print axioms Receipts.Consequences.tested
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
