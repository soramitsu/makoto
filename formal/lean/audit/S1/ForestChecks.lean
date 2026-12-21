import ForestLengths

/-! A computed endpoint must fit usize *before* the next temporary
is added. Nonemptiness follows only after both range aliases exist. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts test add asNum required)

variable {ρ : Env} {ns : List Nat} {g : Call} {s : Cursor} {i r t u j k : Nat}
  {a : Arg} {hs : Facts} {vs : Vars} {c : Code}

theorem array_size_bound (small : ∀ n ∈ ns, n ≤ 65535) (idx : j < ns.length) :
    size ns j ≤ 65535 := by
  simpa [size,idx] using small ns[j] (List.getElem_mem idx)

theorem arg_iff :
    Holds ρ (a.facts i r u) ↔
      ((ρ.ints u = ρ.ints i + a.lo ∧ Word 64 (ρ.ints u)) ∧
       (ρ.ints (u+1) = ρ.ints i + a.hi ∧ Word 64 (ρ.ints (u+1)))) ∧
      (ρ.ints (u+2) = ρ.ints u ∧ Word 64 (ρ.ints (u+2))) ∧
      (ρ.ints (u+3) = ρ.ints (u+1) ∧ Word 64 (ρ.ints (u+3))) ∧
      ρ.ints (u+2) ≤ ρ.ints (u+3) ∧ ρ.ints (u+3) ≤ (ρ.lists r).length := by
  simp only [Arg.facts,holds_append,Cross.asNum_iff,Cross.bounds_iff,add,E.eval]

theorem arg_rows (pre : ∀ τ, Holds τ hs → 0 ≤ τ.ints i ∧ a.lo < a.hi ∧
    τ.ints i + a.hi ≤ (τ.lists r).length ∧ (τ.lists r).length ≤ 65535) :
    Valid (a.rows i r u t j vs hs) := by
  simp only [Arg.rows,valid_cons,valid_nil,and_true,Row.valid,row]
  refine ⟨?_,?_,?_,?_⟩
  · intro τ h
    have := pre τ h
    rw [word_iff]
    simp only [add,E.eval,Word]
    omega
  · intro τ h
    have := pre τ (holds_append.mp h).1
    rw [word_iff]
    simp only [add,E.eval,Word]
    omega
  all_goals
    intro τ h
    simp only [holds_append,Cross.asNum_iff,add,E.eval] at h
    have := pre τ h.1.1
    simp only [E.eval,Makoto.Seq.len]
    first | rw [h.1.2.1,h.2.1] | rw [h.2.1]
  · exact Int.add_le_add_left (Int.ofNat_le.mpr (Nat.le_of_lt this.2.1)) (τ.ints i)
  · exact this.2.2.1

theorem required_ok (fit : a.lo < a.hi) (h : Holds ρ (a.facts i r u)) :
    (required r (u+2)).eval ρ 0 := by
  have vals := arg_iff.mp h
  apply (Cross.required_iff vals.2.1.2.1 vals.2.2.2.2).mpr
  change ρ.ints (u+2) < ρ.ints (u+3)
  omega

def Ready (ns : List Nat) (s : Cursor) (i : Nat) (hs : Facts) (ok : Nat → Prop) :=
  ∀ ρ, Holds ρ hs → Lengths ρ ns s.root ∧ ∃ k : Nat, ρ.ints i = ↑k ∧ ok k

theorem Ready.arg (small : ∀ n ∈ ns, n ≤ 65535) (bound : a.root < ns.length)
    (pre : Ready ns s i hs (a.Fits ns)) :
    Valid (a.rows i (s.root a.root) u t j vs hs) := by
  apply arg_rows
  intro τ h
  obtain ⟨lens,k,eq,lo,hi⟩ := pre τ h
  rw [lens _ bound]
  exact ⟨by omega,lo,by omega,array_size_bound small bound⟩

theorem rows_valid (small : ∀ n ∈ ns, n ≤ 65535) (ord : g.Bounded ns.length)
    (pre : Ready ns s i hs (g.Fits ns)) :
    Valid (s.rows ns.length i g vs hs) := by
  obtain ⟨oa,ob,oc,_⟩ := ord
  simp only [Cursor.rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨Ready.arg small oa.1 ?_,Ready.arg small ob.1 ?_⟩,Ready.arg small oc.1 ?_⟩,?_,?_,?_⟩
  · intro τ h
    obtain ⟨len,k,eq,fit,_⟩ := pre τ (holds_append.mp h).1
    exact ⟨len,k,eq,fit⟩
  · intro τ h
    obtain ⟨len,k,eq,_,fit,_⟩ := pre τ (holds_append.mp (holds_append.mp h).1).1
    exact ⟨len,k,eq,fit⟩
  · intro τ h
    obtain ⟨len,k,eq,_,_,fit⟩ := pre τ (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1
    exact ⟨len,k,eq,fit⟩
  all_goals
    intro τ h
    obtain ⟨prior,ranges⟩ := holds_append.mp h
    obtain ⟨_,_,_,a,b,c⟩ := pre τ (holds_append.mp prior).1
    simp only [Cursor.ranges,holds_append] at ranges
  · exact required_ok a.1 ranges.1.1
  · exact required_ok b.1 ranges.1.2
  · exact required_ok c.1 ranges.2

theorem Code.sufficient (small : ∀ n ∈ ns, n ≤ 65535) (ord : c.Bounded ns.length)
    (pre : Ready ns s i hs (fun k => c.Fits ns k)) :
    Valid ((c.gen ns.length i s).emit vs hs) := by
  induction c generalizing s vs hs with
  | done => exact valid_nil
  | call g more ih =>
    obtain ⟨o,b⟩ := ord
    refine ArrayCall.valid_append.mpr ⟨rows_valid small o ?_,ih b ?_⟩
    · intro τ h
      obtain ⟨len,k,eq,fit,_⟩ := pre τ h
      exact ⟨len,k,eq,fit⟩
    · intro τ h
      obtain ⟨before,after⟩ := holds_append.mp h
      obtain ⟨len,k,eq,_,fit⟩ := pre τ before
      exact ⟨after_lengths len after,k,eq,fit⟩
  | branch cap y z more left right cont =>
    obtain ⟨_,byes,bno,bmore⟩ := ord
    rw [gen]
    refine ArrayCall.valid_append.mpr ⟨ArrayCall.valid_append.mpr
      ⟨left byes ?_,right bno ?_⟩,cont bmore ?_⟩
    · intro τ h
      obtain ⟨prev,arm⟩ := holds_append.mp h
      obtain ⟨len,k,eq,fit,_⟩ := pre τ prev
      simp only [holds_cons,Multi.guardFact,test,E.eval,eq] at arm
      have klt : k < cap := Int.ofNat_lt.mp (of_decide_eq_true (arm.1.symm.trans arm.2.1))
      exact ⟨len,k,eq,by simpa [klt] using fit⟩
    · intro τ h
      obtain ⟨prev,arm⟩ := holds_append.mp h
      obtain ⟨len,k,eq,fit,_⟩ := pre τ prev
      simp only [holds_cons,Multi.guardFact,test,E.eval,eq] at arm
      have kn : ¬k < cap := fun h => of_decide_eq_false (arm.1.symm.trans arm.2.1) (Int.ofNat_lt.mpr h)
      exact ⟨len,k,eq,by simpa [kn] using fit⟩
    · intro τ h
      obtain ⟨prev,arms⟩ := holds_append.mp h
      obtain ⟨len,k,eq,_,fit⟩ := pre τ prev
      refine ⟨join_lengths ?_ ?_ arms,k,eq,fit⟩
      · exact Code.lengths len
      · exact Code.lengths len

end Makoto.S1.Forest
