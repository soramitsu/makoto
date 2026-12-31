import HostTypedWeightedCut

/-! Arbitrarily many steps may be chained. Each weight vector refers
    to the entire current list, including any preceding derived rows.
    A step cannot delete a premise or refer to a later result. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


abbrev Steps := List Cut

def extend : Rows → Steps → Option Rows
  | rs,[] => some rs
  | rs,c::cs => do
    let f ← checked rs c
    extend (rs ++ [f]) cs

variable {rs ts : Rows} {xs : List Int} {steps : Steps}

theorem preserved (facts : Holds xs rs) (pass : extend rs steps = some ts) : Holds xs ts := by
  induction steps generalizing rs with
  | nil => cases pass; exact facts
  | cons c rest ih =>
    obtain ⟨f,check,next⟩ := Option.bind_eq_some_iff.mp pass
    refine ih (append.mpr ⟨facts,?_⟩) next
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact valid facts check

theorem prefixOf (pass : extend rs steps = some ts) :
    ∃ derived, ts = rs ++ derived ∧ derived.length = steps.length := by
  induction steps generalizing rs with
  | nil => cases pass; exact ⟨[],by simp,rfl⟩
  | cons c rest ih =>
    obtain ⟨f,_,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨more,rfl,len⟩ := ih next
    exact ⟨f::more,by simp,by simp [len]⟩

theorem equivalent (pass : extend rs steps = some ts) (xs : List Int) :
    Holds xs ts ↔ Holds xs rs := by
  refine ⟨?_,fun facts => preserved facts pass⟩
  obtain ⟨_,rfl,_⟩ := prefixOf pass
  exact fun facts => (append.mp facts).1

theorem stepAt (pass : extend rs steps = some ts) {i : Nat} {c : Cut} (idx : steps[i]? = some c) :
    ∃ f, ts[rs.length+i]? = some f ∧
      checked (ts.take (rs.length+i)) c = some f ∧ c.weights.length = rs.length+i := by
  induction steps generalizing rs i with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨a,ok,next⟩ := Option.bind_eq_some_iff.mp pass
    cases i with
    | zero =>
      cases idx
      obtain ⟨more,rfl,_⟩ := prefixOf next
      refine ⟨a,?_,?_,by simpa using (dimensions ok).1⟩
      · simp
      simpa using ok
    | succ j =>
      have h := ih next (i := j) idx
      rw [List.length_append,List.length_singleton] at h
      rw [show rs.length+1+j = rs.length+j.succ by omega] at h
      exact h

def contradictory (rs : Rows) :=
  rs.any fun f => decide (f.bias < 0) && f.weights.all (· == 0)

theorem impossible (hit : contradictory rs = true) (facts : Holds xs rs) : False := by
  obtain ⟨f,inside,test⟩ := List.any_eq_true.mp hit
  obtain ⟨neg,z⟩ := Bool.and_eq_true_iff.mp test
  have bound := facts f inside
  rw [Form.run,Form.zeroDot z,Int.add_zero] at bound
  exact (Int.not_lt.mpr bound) (of_decide_eq_true neg)

#print axioms preserved
#print axioms equivalent
#print axioms stepAt
#print axioms impossible
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
