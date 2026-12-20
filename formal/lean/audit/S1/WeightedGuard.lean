import WeightedGoals
import WeightedBytes
import NestSufficient

/-! Evaluate a predicate from its merged SSA facts. A right subtree
is justified only under the edge on which it was evaluated. -/
namespace Makoto.S1.Weighted
open Projection
open Forest (Roots)

variable {ns : List Nat} {g : Guard} {s : Scope} {ρ : Env} {k u r site t : Nat}
  {a : Roots} {hs : Cross.Facts} {vs : Cross.Vars}

theorem load_value {l : Nest.Load} (bound : l.Bounded ns.length)
    (ok : Arrays ns a) (link : Reflects ρ ns s.root a) (pt : Grid.Point ρ s.last s.sum k u)
    (fit : l.Fits ns k u) (h : Holds ρ (l.facts s.view r)) :
    ρ.ints (r+2) = l.value k u a := by
  obtain ⟨⟨idx,copy⟩,tail⟩ := (holds_append.trans (and_congr_left fun _ => holds_append)).mp h
  have x : ρ.ints r = ↑(l.index.atPoint k u) :=
    (Cross.asNum_iff.mp idx).1.trans (Grid.Index.eval_term _ pt)
  have y : ρ.ints (r+1) = ρ.ints r := (Cross.asNum_iff.mp copy).1
  have z : ρ.ints (r+2) = Makoto.Seq.get (ρ.lists (s.root l.root)) (ρ.ints (r+1)) :=
    (holds_cons.mp (holds_cons.mp tail).2).1
  rw [z,y,x]
  exact (link.get bound ok fit).1

namespace Guard

variable {e : Bool} {f v n : Nat} {rhs : Cross.Facts}

theorem skipped (flag : ρ.flags f = e) :
    Holds ρ (merge e f v n rhs) ↔
      ρ.flags (if e then v else v+n+1) = e ∧
      ρ.flags (v+n+2) = ρ.flags (if e then v else v+n+1) := by
  cases e <;> simp only [merge,Bool.false_eq_true,if_false,if_true,holds_append,
    Chain.edges_iff,Forest.guarded_iff] <;>
    simp [holds_cons,holds_nil,Cross.test,E.eval,flag,copy]

theorem taken (flag : ρ.flags f = !e) :
    Holds ρ (merge e f v n rhs) ↔
      (Holds ρ rhs ∧ ρ.flags (if e then v+n+1 else v+n) =
        ρ.flags ((if e then v+1 else v)+(n-1))) ∧
      ρ.flags (v+n+2) = ρ.flags (if e then v+n+1 else v+n) := by
  cases e <;> simp only [merge,Bool.false_eq_true,if_false,if_true,holds_append,
    Chain.edges_iff,Forest.guarded_iff] <;>
    simp [holds_cons,holds_nil,Cross.test,E.eval,flag,copy]

theorem out_neg (p : Guard) (r : Nat) : (neg p).out r = r+p.binders := by
  simp [out,binders]

theorem out_join (e : Bool) (p b : Guard) (r : Nat) :
    (join e p b).out r = r+p.binders+b.binders+2 := by
  simp [out,binders,Nat.add_assoc]

theorem facts_eval (bound : g.Bounded ns.length) (ok : Arrays ns a)
    (link : Reflects ρ ns s.root a) (pt : Grid.Point ρ s.last s.sum k u)
    (safe : g.Safe ns k u a) (h : Holds ρ (g.facts s r)) :
    ρ.flags (g.out r) = g.eval k u a := by
  induction g generalizing r with
  | cmp l x gt =>
    rw [facts,holds_append,holds_append,Cross.holds_one] at h
    have left := load_value bound.1 ok link pt safe.1 h.1.1
    have right := load_value bound.2 ok link pt safe.2 h.1.2
    change ρ.flags (r+6) = _
    cases gt <;> simpa [Nest.compareFact,E.eval,eval,Nest.pairValue,left,right] using h.2
  | neg p ih =>
    rw [facts,holds_append,Cross.holds_one] at h
    have eq := ih bound safe h.1
    rw [out_neg,eval,← eq]
    exact h.2
  | join e p b ih jt =>
    rw [facts,holds_append] at h
    have eq := ih bound.1 safe.1 h.1
    rw [out_join,eval]
    split
    · rename_i skip
      obtain ⟨x,y⟩ := (skipped (eq.trans skip)).mp h.2
      exact y.trans x
    rename_i take
    have neq : p.eval k u a = !e := by cases e <;> simp_all
    obtain ⟨⟨body,copy⟩,last⟩ := (taken (eq.trans neq)).mp h.2
    exact last.trans (copy.trans (jt bound.2 (safe.2 take) body))

theorem valid_rows (tiny : ∀ n ∈ ns, n ≤ 65535) (bound : g.Bounded ns.length)
    (pre : ∀ τ, Holds τ hs → ∃ k u a, Arrays ns a ∧ Reflects τ ns s.root a ∧
      Grid.Point τ s.last s.sum k u ∧ g.Safe ns k u a) :
    Valid (g.rows s r site t vs hs) := by
  induction g generalizing r site t vs hs with
  | cmp l x gt =>
    rw [rows,ArrayCall.valid_append]
    refine ⟨Nest.Load.valid_rows tiny bound.1.1 ?_,
      Nest.Load.valid_rows tiny bound.2.1 ?_⟩
    · intro τ h
      obtain ⟨k,u,a,ok,link,pt,fit⟩ := pre τ h
      exact ⟨link.lengths ok,k,u,pt,fit.1⟩
    intro τ h
    obtain ⟨k,u,a,ok,link,pt,fit⟩ := pre τ (holds_append.mp h).1
    exact ⟨link.lengths ok,k,u,pt,fit.2⟩
  | neg p ih => exact ih bound pre
  | join e p b ih jt =>
    rw [rows,ArrayCall.valid_append]
    refine ⟨ih bound.1 ?_,jt bound.2 ?_⟩
    · intro τ h
      obtain ⟨k,u,a,ok,link,pt,fit⟩ := pre τ h
      exact ⟨k,u,a,ok,link,pt,fit.1⟩
    intro τ h
    rw [holds_append,holds_append,Cross.holds_one] at h
    obtain ⟨k,u,a,ok,link,pt,fit⟩ := pre τ h.1.1
    have eq := facts_eval bound.1 ok link pt fit.1 h.1.2
    have flag : τ.flags (p.out r) = !e := h.2
    exact ⟨k,u,a,ok,link,pt,fit.2 (by rw [← eq,flag]; cases e <;> decide)⟩

end Guard
end Makoto.S1.Weighted
