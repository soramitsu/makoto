import HostMixedReceiptSampleExtension

/-! Interpret the observed byte reads using the original sequence
    and indices. A symbolic index may be negative or past the end.
    The other two indices are nonnegative literals. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Digits
open Reads

structure Triple where
  source : Var
  index : Term
  first : Nat
  second : Nat

namespace Triple
def list (s : Triple) := Term.var s.source.name
def read (s : Triple) (i : Term) := Term.get (.Int .U8) s.list i
def left (s : Triple) := Term.int s.first
def right (s : Triple) := Term.int s.second

def aliases (s : Triple) (n : Nat) : List Term := [
  (s.read s.index).eq (aux n),(s.read s.left).eq (aux (n+1)),(s.read s.right).eq (aux (n+2))]

noncomputable def assign [Meaning] (s : Triple) (n : Nat) (p : Schema.Program) (ρ : Valuation) : Valuation
  | .free i ty =>
    if i < n then ρ (.free i ty)
    else if i = n then (s.read s.index).val p ρ
    else if i = n+1 then (s.read s.left).val p ρ
    else (s.read s.right).val p ρ
  | .bound i => ρ (.bound i)

variable [Meaning] {p : Schema.Program} {s : Triple} {ρ : Valuation} {n : Nat}

theorem preserved : Agree n ρ (s.assign n p ρ) :=
  ⟨fun _ _ lt => by simp [assign,lt],fun _ => rfl⟩

theorem integer (typed : Fit p false (.Slice (.Int .U8)) (ρ s.source.name))
    (i : Term) : Fit p false .MathInt ((s.read i).val p ρ) := by
  simp only [read,list,Term.valGet,Term.valVar]
  generalize ρ s.source.name = d at typed ⊢
  cases typed with
  | @slice t xs len all =>
    rw [Image.childrenNode,nth]
    split
    · cases hit : xs[(i.val p ρ).num.toNat]? with
      | none => exact .math
      | some v =>
        simp only [Option.getD_some]
        have ok := all _ (List.mem_of_getElem? hit)
        cases ok
        exact .math
    exact .math

theorem newTyped (typed : Fit p false (.Slice (.Int .U8)) (ρ s.source.name))
    {j : Nat} (le : n ≤ j) :
    Fit p false .MathInt (s.assign n p ρ (.free j .MathInt)) := by
  rw [assign,if_neg (Nat.not_lt.mpr le)]
  split
  · exact integer typed _
  split <;> exact integer typed _

theorem names (lt : s.source.id < n) (small : s.index.low n = true) :
    ∀ h ∈ s.aliases n, h.holds p (s.assign n p ρ) := by
  have a : (s.read s.index).low n = true := by
    simp [read,list,Term.low,Var.name,lt,small]
  have b : (s.read s.left).low n = true := by
    simp [read,list,Term.low,Var.name,lt,left]
  have c : (s.read s.right).low n = true := by
    simp [read,list,Term.low,Var.name,lt,right]
  simp only [aliases,List.forall_mem_cons,Term.holdsEq,← Term.sameVal a preserved,
    ← Term.sameVal b preserved,← Term.sameVal c preserved]
  simp [aux,assign,show ¬n+1 < n by omega,show ¬n+2 < n by omega]

end Triple
end Receipts.Digits
#print axioms Receipts.Digits.Triple.integer
#print axioms Receipts.Digits.Triple.newTyped
#print axioms Receipts.Digits.Triple.names
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
