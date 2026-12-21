import WeightedGoals
import WeightedBytes
import GridCuts

/-! Each loop cut retains the current byte arrays, so aliasing of
reads is reflected by a single valuation. The three machine-word
checks use the exact intermediate expressions emitted for this level. -/
namespace Makoto.S1.Weighted
open Projection
open Grid (Point)
open Forest (Lengths)

variable {q : Shape} {s : Scope} {ρ : Env} {d : Layer} {ds : List Layer} {b : Bool}

def Inputs (q : Shape) (ρ : Env) :=
  Forest.Arrays ρ q.sizes 0 ∧ ρ.ints q.sizes.length ≤ ↑q.l ∧ ρ.ints (q.sizes.length+2) ≤ ↑q.m

theorem initial_iff : Holds ρ q.initialScope.hs ↔
    let n := q.sizes.length
    (Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints n) ∧ Word 8 (ρ.ints (n+1)) ∧
      Word 64 (ρ.ints (n+2)) ∧ ρ.ints n ≤ ↑q.l ∧ ρ.ints (n+2) ≤ ↑q.m) ∧
    ρ.ints (n+3) = 0 ∧ Word 64 (ρ.ints (n+3)) := by
  simp only [Shape.initialScope,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,
    word_iff,Cross.asNum_iff,Cross.less,E.eval,and_assoc]
  rfl

def Prepared (q : Shape) (s : Scope) (ds : List Layer) :=
  ∀ ρ, Holds ρ s.hs → Inputs q ρ ∧ Arrays q.sizes (live ρ s.root) ∧
    ∃ k u, Point ρ s.last s.sum k u ∧ q.Accept u k ds

theorem first_prepared (safe : q.Safe) : Prepared q q.initialScope q.layers := by
  intro ρ h
  obtain ⟨⟨arr,_,_,_,a,b⟩,zero,_⟩ := initial_iff.mp h
  refine ⟨⟨arr,a,b⟩,?_,0,0,⟨zero,zero⟩,safe⟩
  apply live_ok
  intro j hj
  simpa only [Shape.initialScope,id,Nat.zero_add] using (arr j hj)

theorem init_prefix (h : Holds ρ (s.cut q d b)) : Holds ρ s.hs :=
  (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1

theorem cut_lengths (entry : Inputs q ρ) (h : Holds ρ (s.cut q d b)) :
    Lengths ρ q.sizes (Grid.rootAt q.cuts (s.base+1)) :=
  (Grid.cutFacts_iff.mp (holds_append.mp (holds_append.mp h).1).2).lengths entry.1

theorem after_prefix (h : Holds ρ (s.after q ds).2) : Holds ρ s.hs := by
  cases ds with
  | nil =>
    have reads : Holds ρ (s.readFacts q) := (holds_append.mp h).1
    exact (holds_append.mp reads).1
  | cons d ds => exact init_prefix h

theorem descend (h : Holds ρ (s.subFacts q d)) :
    (Cross.less (s.slot q+3) d.cap).eval ρ 0 ∧
    (Cross.rank (s.slot q) (s.slot q+3)).eval ρ 0 ∧
    ∃ n : Nat, ρ.ints (s.slot q+3) = ↑n ∧ n < d.cap := by
  obtain ⟨cut,step⟩ := holds_append.mp h
  exact Grid.decrease (holds_append.mp cut).2 step

theorem cut_arrays (entry : Inputs q ρ) (h : Holds ρ (s.cut q d b)) :
    Arrays q.sizes (live ρ (Grid.rootAt q.cuts (s.base+1))) := by
  have cut := Grid.cutFacts_iff.mp (holds_append.mp (holds_append.mp h).1).2
  apply live_ok
  intro j hj
  unfold Grid.rootAt
  split
  · exact cut j (by assumption)
  simpa only [Nat.zero_add] using entry.1 j hj

theorem Prepared.key (pre : Prepared q s (d::ds)) (h : Holds ρ (s.keyFacts q d)) :
    ∃ n u : Nat, ρ.ints (s.key q) = ↑n ∧ ρ.ints s.sum = ↑u ∧
      d.next u n < 2^64 ∧ q.Accept (d.next u n) n ds := by
  obtain ⟨step,key⟩ := holds_append.mp h
  obtain ⟨_,_,_,u,pt,ok⟩ := pre ρ (init_prefix (holds_append.mp step).1)
  obtain ⟨n,eq,lt⟩ := (descend step).2.2
  rw [Shape.Accept] at ok
  exact ⟨n,u,(Cross.asNum_iff.mp key).1.trans eq,pt.2,ok.2 n lt⟩

theorem Prepared.plus (pre : Prepared q s (d::ds)) (h : Holds ρ (s.shiftFacts q d)) :
    ∃ n u : Nat, ρ.ints (s.key q) = ↑n ∧ (s.plus q).eval ρ 0 = ↑u ∧
      u < 2^64 ∧ q.Accept u n ds := by
  obtain ⟨before,shift⟩ := holds_append.mp h
  obtain ⟨key,prod⟩ := holds_append.mp before
  obtain ⟨n,u,eq,sum,ok⟩ := pre.key key
  refine ⟨n,d.next u n,eq,?_,ok⟩
  simp [Scope.plus,E.eval,(Cross.asNum_iff.mp prod).1,(Cross.asNum_iff.mp shift).1,
    Scope.prod,Scope.shift,Layer.next,sum,eq]

theorem shift_prefix (h : Holds ρ (s.shiftFacts q d)) : Holds ρ (s.subFacts q d) :=
  (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1

theorem Prepared.push (pre : Prepared q s (d::ds)) : Prepared q (s.push q d) ds := by
  intro ρ h
  obtain ⟨step,add⟩ := holds_append.mp h
  have cut := (holds_append.mp (shift_prefix step)).1
  have ins := (pre ρ (init_prefix cut)).1
  obtain ⟨n,u,eq,sum,_,rest⟩ := pre.plus step
  exact ⟨ins,cut_arrays ins cut,n,u,⟨eq,(Cross.asNum_iff.mp add).1.trans sum⟩,rest⟩

private theorem word_nat {n : Nat} (h : n < 2^64) : Word 64 n := by
  unfold Word
  omega

theorem Prepared.control (pre : Prepared q s (d::ds)) : Valid (s.control q d ds) := by
  simp only [Scope.control,valid_cons,valid_nil,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro ρ h
    obtain ⟨before,init⟩ := holds_append.mp h
    obtain ⟨⟨_,l,m⟩,_,_,_,_,ok⟩ := pre ρ before
    rw [Shape.Accept] at ok
    have le := ok.1
    change ρ.ints s.base ≤ ↑d.cap
    rw [(Cross.asNum_iff.mp init).1]
    cases b : d.second <;> simp [Layer.seed,b,E.eval] at le ⊢ <;> omega
  · intro ρ h
    exact (descend (shift_prefix (holds_append.mp (after_prefix h)).1)).1
  · intro ρ h
    exact (descend (shift_prefix (holds_append.mp (after_prefix (holds_append.mp h).1)).1)).2.1
  · intro ρ h
    exact Grid.dec_word (holds_append.mp h).2
  · intro ρ h
    obtain ⟨n,u,eq,_,small,_⟩ := pre.key h
    apply (word_iff _ _ (s.prod q d)).mpr
    have prod : (s.prod q d).eval ρ 0 = ↑(n*d.weight) := by simp [Scope.prod,E.eval,eq]
    rw [prod]
    unfold Layer.next at small
    exact word_nat (n := n*d.weight) (by omega)
  · intro ρ h
    obtain ⟨n,u,_,eq,small,_⟩ := pre.key (holds_append.mp h).1
    apply (word_iff _ _ (s.shift d)).mpr
    have bias : (s.shift d).eval ρ 0 = ↑(u+d.bias) := by simp [Scope.shift,E.eval,eq]
    rw [bias]
    unfold Layer.next at small
    exact word_nat (n := u+d.bias) (by omega)
  · intro ρ h
    obtain ⟨_,_,_,eq,small,_⟩ := pre.plus h
    apply (word_iff _ _ (s.plus q)).mpr
    rw [eq]
    exact word_nat small

end Makoto.S1.Weighted
