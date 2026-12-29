import DataRankedFiniteRows
import DataRankedClosed

/-! Choose a solution of the finite recurrences, then solve the
    digit equations and ranked functions. Only the remaining answers
    need to be supplied to obtain a solution on the checked subset. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def remaining (p : Program) (pending : Nat → Bool) (i : Nat) : Bool :=
  known p i || pending i

def check (p : Program) (pending : Nat → Bool) (u : Plan) : Bool :=
  Foundation.check p (fun i => (Digits.code p i).isSome) (remaining p pending) u &&
    p.specFns.zipIdx.all fun (_,i) => !(known p i && pending i)

@[reducible] noncomputable def fill (p : Program) (pending : Nat → Bool) (u : Plan)
    (chosen other : Meaning) : Meaning :=
  Foundation.fill p (Digits.foundation p) (remaining p pending) u
    (Independent.overlay (known p) chosen other)

variable {p : Program} {pending : Nat → Bool} {u : Plan} {M N : Meaning}

theorem transfer (satisfied : Extend.Holds p (known p) M) (same : Same N M (known p)) :
    Extend.Holds p (known p) N := by
  intro i f xs hit accepted
  have shape := (recognized accepted).choose_spec f hit
  obtain ⟨a,h⟩ := same i accepted
  have row := satisfied i f xs hit accepted
  rw [shape N,a,h,← shape M]
  exact row

theorem solved (ok : check p pending u = true) (chosen : Extend.Holds p (known p) M)
    (b : Meaning) :
    Extend.Holds p (Extend.rest pending) (fill p pending u M b) ∧
    Same (fill p pending u M b) M (known p) ∧
    Same (fill p pending u M b) b (fun i => Residual.declared p i && pending i) := by
  obtain ⟨plan,apart⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sat,orig⟩ := Foundation.solved (Digits.valid p) plan
    (Independent.overlay (known p) M b)
  have keep : Same (fill p pending u M b) M (known p) := by
    intro i present
    obtain ⟨f,hit,_⟩ := (Option.any_eq_true ..).mp present
    have inside : Residual.declared p i = true :=
      decide_eq_true (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨a,h⟩ := orig i (by simp [inside,remaining,present])
    exact ⟨a.trans (if_pos present),h.trans (if_pos present)⟩
  refine ⟨?_,keep,?_⟩
  · intro i f xs hit yes
    cases present : known p i with
    | true => exact transfer chosen keep i f xs hit present
    | false => exact sat i f xs hit (by simpa [Extend.rest,remaining,present] using yes)
  · intro i take
    obtain ⟨inside,yes⟩ := Bool.and_eq_true_iff.mp take
    have bound : i < p.specFns.length := of_decide_eq_true inside
    have row := List.all_eq_true.mp apart (p.specFns[i],i)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound))
    have miss : known p i = false := by simpa [yes] using row
    obtain ⟨a,h⟩ := orig i (by simp [remaining,inside,yes])
    exact ⟨a.trans (if_neg (by simp [miss])),h.trans (if_neg (by simp [miss]))⟩

theorem existsMeaning (ok : check p pending u = true) (b : Meaning) :
    ∃ M, Extend.Holds p (Extend.rest pending) M ∧
      Same M b (fun i => Residual.declared p i && pending i) := by
  have chosen : Extend.Holds p (known p) (model p) :=
    supplied (fun _ _ => ⟨rfl,rfl⟩)
  obtain ⟨sat,_,same⟩ := solved ok chosen b
  exact ⟨_,sat,same⟩

theorem completion (ok : check p pending u = true) :
    (∃ M, Follows p M) ↔ ∃ chosen b, Extend.Holds p (known p) chosen ∧
      Extend.Holds p pending (fill p pending u chosen b) := by
  constructor
  · rintro ⟨M,all⟩
    have chosen : Extend.Holds p (known p) M := fun i f xs hit _ => all i f xs hit
    refine ⟨M,M,chosen,?_⟩
    obtain ⟨sat,kept,base⟩ := solved ok chosen M
    have plan := (Bool.and_eq_true_iff.mp ok).1
    have eq : Same (fill p pending u M M) M (Residual.declared p) := by
      apply Foundation.determined (Digits.valid p) plan
      · intro i f xs hit take
        simp [Extend.rest,remaining] at take
        exact sat i f xs hit (by simp [Extend.rest,take.2])
      · exact fun i f xs hit _ => all i f xs hit
      · intro i h
        obtain ⟨inside,r⟩ := Bool.and_eq_true_iff.mp h
        rcases Bool.or_eq_true_iff.mp r with yes | yes
        · exact kept i yes
        · exact base i (by simp [inside,yes])
    intro i f xs hit _
    have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp plan).1).2
    have covered := List.all_eq_true.mp checked f (List.mem_of_getElem? hit)
    have e := eq.mean (p := p) f.body (.given f xs) covered
    obtain ⟨a,h⟩ := eq i (decide_eq_true (List.getElem?_eq_some_iff.mp hit).choose)
    rw [a,h,e]
    exact all i f xs hit
  · rintro ⟨chosen,b,valid,rest⟩
    refine ⟨fill p pending u chosen b,?_⟩
    intro i f xs hit
    cases yes : pending i with
    | true => exact rest i f xs hit yes
    | false => exact (solved ok valid b).1 i f xs hit (by simp [Extend.rest,yes])

#print axioms transfer
#print axioms solved
#print axioms existsMeaning
#print axioms completion
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
