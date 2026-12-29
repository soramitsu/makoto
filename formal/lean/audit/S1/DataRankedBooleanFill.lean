import DataRankedBooleanModel

/-! First solve equations independent of the positive group, then
    the simultaneous Boolean equations, then ranked callers. Each
    extension preserves all earlier definitions and the requested
    answers on any remaining rows. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Positive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def initial (pending group later : Nat → Bool) (i : Nat) : Bool :=
  pending i || group i || later i

def stages (p : Program) (pending group later : Nat → Bool) : Bool :=
  p.specFns.zipIdx.all fun (f,i) =>
    if pending i then !group i && !later i
    else if group i then !later i && says (Extend.rest later) f.body
    else later i || says (prior p group later) f.body

def plan (p : Program) (pending group later : Nat → Bool) (u : Plan) : Bool :=
  Padded.check p (initial pending group later) u && check p group later &&
    stages p pending group later && Extend.scanRest p (Extend.rest later) u

variable {p : Program} {pending group later : Nat → Bool} {u : Plan}

theorem solve (ok : plan p pending group later u = true) : Supply.Solvable p pending := by
  simp only [plan,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨base,positive⟩,layout⟩,rank⟩ := ok
  intro b
  obtain ⟨B,before,kept⟩ := Padded.existsMeaning base b
  let mid := model p group B
  let final := Extend.model p (Extend.rest later) mid (u.rank p)
  have same : Same final mid (Extend.rest later) := Extend.same _ _ _ _
  have old : Same final B (prior p group later) := by
    intro i hit
    simp [prior] at hit
    obtain ⟨v,t⟩ := same i (by simp [Extend.rest,hit.2])
    obtain ⟨a,h⟩ := keeps p group B i (by simp [Extend.rest,hit.1.2])
    exact ⟨v.trans a,t.trans h⟩
  refine ⟨final,?_,?_⟩
  · intro i f xs hit take
    have row := List.all_eq_true.mp layout (f,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
    have miss : pending i = false := by simpa [Extend.rest] using take
    have inside : Residual.declared p i = true :=
      decide_eq_true (List.getElem?_eq_some_iff.mp hit).choose
    cases after : later i with
    | true =>
      exact Extend.solved (Extend.scanned rank) mid i f xs hit (by simp [Extend.rest,after])
    | false =>
      cases chosen : group i with
      | true =>
        simp [miss,chosen,after] at row
        obtain ⟨v,t⟩ := same i (by simp [Extend.rest,after])
        rw [v,t,same.mean (p := p) f.body (.given f xs) row]
        exact solved positive B i f xs hit chosen
      | false =>
        simp [miss,chosen,after] at row
        obtain ⟨v,t⟩ := old i (by simp [prior,inside,chosen,after])
        rw [v,t,old.mean (p := p) f.body (.given f xs) row]
        exact before i f xs hit (by simp [Extend.rest,initial,miss,chosen,after])
  · intro i h
    obtain ⟨inside,take⟩ := Bool.and_eq_true_iff.mp h
    have bound : i < p.specFns.length := of_decide_eq_true inside
    have row := List.all_eq_true.mp layout (p.specFns[i],i)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound))
    simp [take] at row
    obtain ⟨v,t⟩ := old i (by simp [prior,inside,row.1,row.2])
    obtain ⟨a,h⟩ := kept i (by simp [inside,initial,take])
    exact ⟨v.trans a,t.trans h⟩

def combined (group later : Nat → Bool) : Supply.Check :=
  fun p pending u => plan p pending group later u

theorem sound (group later : Nat → Bool) : Supply.Sound (combined group later) :=
  fun ok => solve ok

theorem modeled (ok : plan p (fun _ => false) group later u = true) : ∃ M, Follows p M :=
  Supply.modeled (u := u) (test := combined group later) (sound group later) ok

open Package
variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

theorem correct (ok : Supply.verifyAt (combined group later) r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      (∃ M, Follows p M) ∧ ∀ [M : Meaning], Follows p M → Package.Correct p :=
  Supply.correct (sound group later) ok

#print axioms solve
#print axioms sound
#print axioms modeled
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Positive
