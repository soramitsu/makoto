import GridGoals
import ForestChecks

/-! Relate each typed arithmetic operand to its own cut value. Word
bounds precede the aliases and nonemptiness is a separate obligation. -/
namespace Makoto.S1.Grid
open Projection
open Cross (Vars Facts required)
open Forest (Cursor Lengths array_size_bound)

variable {ρ : Env} {ns : List Nat} {g : Call} {s : Cursor} {i j r t u site n k : Nat}
  {a : Arg} {hs : Facts} {vs : Vars}

def Point (ρ : Env) (i j n k : Nat) := ρ.ints i = ↑n ∧ ρ.ints j = ↑k

theorem Index.eval_term (e : Index) (pt : Point ρ i j n k) :
    (e.term i j).eval ρ 0 = ↑(e.atPoint n k) := by
  cases h : e.inner <;> simp [term,base,atPoint,h,Cross.add,E.eval,pt.1,pt.2]

theorem Arg.facts_iff (pt : Point ρ i j n k) :
    Holds ρ (a.facts i j r u) ↔
      ((ρ.ints u = ↑(a.lo.atPoint n k) ∧ Word 64 (ρ.ints u)) ∧
       (ρ.ints (u+1) = ↑(a.hi.atPoint n k) ∧ Word 64 (ρ.ints (u+1)))) ∧
      (ρ.ints (u+2) = ρ.ints u ∧ Word 64 (ρ.ints (u+2))) ∧
      (ρ.ints (u+3) = ρ.ints (u+1) ∧ Word 64 (ρ.ints (u+3))) ∧
      ρ.ints (u+2) ≤ ρ.ints (u+3) ∧ ρ.ints (u+3) ≤ (ρ.lists r).length := by
  simp only [facts,holds_append,Cross.asNum_iff,Cross.bounds_iff,Index.eval_term _ pt,E.eval]

def RowReady (ns : List Nat) (s : Cursor) (i j : Nat) (hs : Facts) (ok : Nat → Nat → Prop) :=
  ∀ ρ, Holds ρ hs → Lengths ρ ns s.root ∧ ∃ n k, Point ρ i j n k ∧ ok n k

theorem RowReady.arg (small : ∀ z ∈ ns, z ≤ 65535) (bound : a.root < ns.length)
    (pre : RowReady ns s i j hs (a.Fits ns)) :
    Valid (a.rows i j (s.root a.root) u t site vs hs) := by
  have tiny := array_size_bound small bound
  simp only [Arg.rows,valid_cons,valid_nil,and_true,Row.valid,row]
  refine ⟨?_,?_,?_,?_⟩
  · intro τ h
    obtain ⟨_,_,_,pt,lo,hi⟩ := pre τ h
    rw [word_iff,Index.eval_term _ pt]
    unfold Word
    omega
  · intro τ h
    obtain ⟨_,_,_,pt,lo,hi⟩ := pre τ (holds_append.mp h).1
    rw [word_iff,Index.eval_term _ pt]
    unfold Word
    omega
  all_goals
    intro τ h
    simp only [holds_append,Cross.asNum_iff] at h
    obtain ⟨len,_,_,pt,lo,hi⟩ := pre τ h.1.1
    simp only [E.eval,Makoto.Seq.len,h.1.2.1,h.2.1,Index.eval_term _ pt,len _ bound]
  · exact Int.ofNat_le.mpr (Nat.le_of_lt lo)
  · exact Int.ofNat_le.mpr hi

theorem Arg.required_ok (pt : Point ρ i j n k) (fit : a.Fits ns n k)
    (h : Holds ρ (a.facts i j r u)) : (required r (u+2)).eval ρ 0 := by
  have vals := (facts_iff pt).mp h
  apply (Cross.required_iff vals.2.1.2.1 vals.2.2.2.2).mpr
  have := fit.1
  change ρ.ints (u+2) < ρ.ints (u+3)
  omega

theorem Call.rows_valid (small : ∀ z ∈ ns, z ≤ 65535) (ord : g.Bounded ns.length)
    (pre : RowReady ns s i j hs (g.Fits ns)) :
    Valid (g.rows s ns.length i j vs hs) := by
  obtain ⟨oa,ob,oc,_⟩ := ord
  simp only [rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨RowReady.arg small oa.1 ?_,RowReady.arg small ob.1 ?_⟩,RowReady.arg small oc.1 ?_⟩,?_,?_,?_⟩
  · intro τ h
    obtain ⟨len,n,k,pt,fit,_⟩ := pre τ (holds_append.mp h).1
    exact ⟨len,n,k,pt,fit⟩
  · intro τ h
    obtain ⟨len,n,k,pt,_,fit,_⟩ := pre τ (holds_append.mp (holds_append.mp h).1).1
    exact ⟨len,n,k,pt,fit⟩
  · intro τ h
    obtain ⟨len,n,k,pt,_,_,fit⟩ := pre τ (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1
    exact ⟨len,n,k,pt,fit⟩
  all_goals
    intro τ h
    obtain ⟨prior,ranges⟩ := holds_append.mp h
    obtain ⟨_,_,_,pt,a,b,c⟩ := pre τ (holds_append.mp prior).1
    simp only [rangeFacts,holds_append] at ranges
  · exact Arg.required_ok pt a ranges.1.1
  · exact Arg.required_ok pt b ranges.1.2
  · exact Arg.required_ok pt c ranges.2

end Makoto.S1.Grid
