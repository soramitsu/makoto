import GridChecks
import ForestOuter

/-! Recover the two independent counters and the current arrays from
the hypotheses. An unmodified root keeps its entry binder at both cuts. -/
namespace Makoto.S1.Grid
open Projection
open Forest (Lengths size)

variable {ρ : Env} {ns js : List Nat} {d r v : Nat} {b : Bool} {q : Shape}

def CutAt (ρ : Env) (ns js : List Nat) (d : Nat) :=
  ∀ j ∈ js, Projection.Array (size ns j) (ρ.lists (d + js.idxOf j))

theorem cutFacts_iff : Holds ρ (cutFacts ns js d) ↔ CutAt ρ ns js d := by
  constructor
  · intro h j hj
    exact Cross.array_ok.mp (h _ (List.mem_map_of_mem hj))
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact Cross.array_ok.mpr (h j hj)

theorem CutAt.lengths (cut : CutAt ρ ns js d) (entry : Forest.Arrays ρ ns 0) :
    Lengths ρ ns (rootAt js d) := by
  intro j hj
  unfold rootAt
  split
  · exact (cut j (by assumption)).1
  simpa only [Nat.zero_add] using (entry j hj).1

theorem counter_iff : Holds ρ (counter r v b) ↔
    Word 64 (ρ.ints r) ∧ ρ.ints r ≤ ↑v ∧ ρ.flags (r+1) = decide (ρ.ints r > 0) ∧
      ρ.flags (r+1) = b := by
  simp only [counter,holds_cons,holds_nil,and_true,word_iff,Cross.less,Cross.test,E.eval]
  rfl

theorem down_iff : Holds ρ (down r) ↔
    (ρ.ints (r+2) = ρ.ints r - 1 ∧ Word 64 (ρ.ints (r+2))) ∧
    ρ.ints (r+3) = ρ.ints (r+2) ∧ Word 64 (ρ.ints (r+3)) := by
  simp only [down,holds_append,Cross.asNum_iff,Cross.dec,E.eval]
  rfl

theorem dec_word (h : Holds ρ (counter r v true)) :
    (word 64 (Cross.dec r 1)).eval ρ 0 := by
  obtain ⟨word,_,a,b⟩ := counter_iff.mp h
  have := of_decide_eq_true (a.symm.trans b)
  apply (word_iff _ _ _).mpr
  change Word 64 (ρ.ints r - 1)
  unfold Word at word ⊢
  omega

theorem decrease (h : Holds ρ (counter r v true)) (step : Holds ρ (down r)) :
    (Cross.less (r+3) v).eval ρ 0 ∧ (Cross.rank r (r+3)).eval ρ 0 ∧
      ∃ n : Nat, ρ.ints (r+3) = ↑n ∧ n < v := by
  obtain ⟨word,lim,_,_⟩ := counter_iff.mp h
  obtain ⟨⟨eq,_⟩,same,lo,_⟩ := down_iff.mp step
  have := word.1
  change ρ.ints (r+3) ≤ ↑v ∧ (0 ≤ ρ.ints r ∧ ρ.ints (r+3) < ρ.ints r) ∧ _
  exact ⟨by omega,by omega,(ρ.ints (r+3)).toNat,by omega,by omega⟩

theorem setup_iff : Holds ρ q.setup ↔
    let n := q.sizes.length
    (Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints n) ∧ Word 8 (ρ.ints (n+1)) ∧
      Word 64 (ρ.ints (n+2)) ∧ ρ.ints n ≤ ↑q.l ∧ ρ.ints (n+2) ≤ ↑q.m) ∧
    ρ.ints (n+3) = ρ.ints n ∧ Word 64 (ρ.ints (n+3)) := by
  simp only [Shape.setup,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,word_iff,
    Cross.asNum_iff,Cross.less,E.eval,and_assoc]

theorem outer_decrease (h : Holds ρ q.innerInit) :
    (Cross.less (q.outerSlot+3) q.v).eval ρ 0 ∧
    (Cross.rank q.outerSlot (q.outerSlot+3)).eval ρ 0 ∧
    ∃ n : Nat, ρ.ints (q.outerSlot+3) = ↑n ∧ n < q.v := by
  obtain ⟨out,step⟩ := holds_append.mp (holds_append.mp h).1
  exact decrease (holds_append.mp out).2 step

theorem inner_decrease (h : Holds ρ q.body) :
    (Cross.less (q.innerSlot+3) q.w).eval ρ 0 ∧
    (Cross.rank q.innerSlot (q.innerSlot+3)).eval ρ 0 ∧
    ∃ k : Nat, ρ.ints (q.innerSlot+3) = ↑k ∧ k < q.w := by
  obtain ⟨inside,step⟩ := holds_append.mp h
  exact decrease (holds_append.mp inside).2 step

theorem inner_start (h : Holds ρ (q.inside b)) : Holds ρ q.innerInit :=
  (holds_append.mp (holds_append.mp h).1).1

theorem outside_setup (h : Holds ρ (q.outside b)) : Holds ρ q.setup :=
  (holds_append.mp (holds_append.mp h).1).1

theorem body_ready (safe : q.Safe) :
    RowReady q.sizes q.startCursor (q.outerSlot+3) (q.innerSlot+3) q.body q.Fits := by
  intro ρ h
  have inside := (holds_append.mp h).1
  have init := inner_start inside
  have out := (holds_append.mp (holds_append.mp init).1).1
  have cut := cutFacts_iff.mp (holds_append.mp (holds_append.mp inside).1).2
  obtain ⟨n,hn,lt⟩ := (outer_decrease init).2.2
  obtain ⟨k,hk,le⟩ := (inner_decrease h).2.2
  exact ⟨cut.lengths (setup_iff.mp (outside_setup out)).1.1,n,k,⟨hn,hk⟩,safe.2.2 n lt k le⟩

end Makoto.S1.Grid
