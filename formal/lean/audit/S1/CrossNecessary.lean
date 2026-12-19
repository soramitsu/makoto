import CrossWitness

/-! Probe entry, the exit edge, the smallest positive counter, and
the largest counter admitted by the guard or invariant. No reachability
assumption about the loop cut is needed for universally valid rows. -/
namespace Makoto.S1.Cross
open Projection
set_option maxHeartbeats 2800000

variable {q : Shape} {n i l v d k : Nat}

def sample (n i c : Nat) (flag : Bool) : Env :=
  { lists := fun _ => List.replicate n 0
    ints := fun j => if j = 1 ∨ j = 3 then i else if j = 5 then c else 0
    flags := fun _ => flag }

private theorem fits (small : i < 2^64) : Word 64 i := by unfold Word; omega
private theorem zeros (m : Nat) : Array m (List.replicate m 0) :=
  ⟨List.length_replicate,zero_bytes m⟩

private theorem sample_input {c : Nat} {f : Bool} (small : i < 2^64) :
    Input (sample n i c f) n := ⟨zeros n,fits small,by change Word 8 0; unfold Word; decide⟩

private theorem sample_init {c : Nat} {f : Bool} (small : i < 2^64) (lim : i ≤ l) :
    Init (sample n i c f) n l :=
  ⟨⟨sample_input small,Int.ofNat_le.mpr lim⟩,rfl,fits small⟩

private theorem exit_join {facts : Facts} {r s t : Nat} :
    Holds (sample n i 0 false) (joinFacts (test 3 true) (test 3 false) facts r s t) :=
  join_iff.mpr ⟨Or.inr rfl,fun yes => False.elim ((by decide : false ≠ true) yes),fun _ => rfl⟩

private theorem branch_facts (lt : k < l) (small : l < 2^64) :
    let b := branch q.n l
    Holds (b.probe q k [0,k]) b.facts := by
  exact branch_iff.mpr ⟨⟨⟨Block.probe_array (by simp [branch]),fits (Nat.lt_trans lt small),
    by change Word 8 0; unfold Word; decide⟩,(decide_eq_true (Int.ofNat_lt.mpr lt)).symm⟩,rfl⟩

private theorem recur_facts (pos : 0 < l) (small : l < 2^64) (step : d ≤ l) :
    let b := recur q.n l d
    Holds (b.probe q (l-d) [0,l,0,0,↑(l-d)]) b.facts := by
  refine recur_iff.mpr ⟨⟨⟨⟨⟨Block.probe_array (by simp [recur]),fits small,
    by change Word 8 0; unfold Word; decide⟩,Int.le_refl _⟩,
    (decide_eq_true (show (l : Int) > 0 by omega)).symm⟩,rfl⟩,?_,?_⟩
  · exact Int.ofNat_sub step
  · exact fits (show l-d < 2^64 by omega)

private theorem loop_facts (pos : 0 < v) (small : v < 2^64) (step : d ≤ v) :
    let b := loop q.n l v d
    Holds (b.probe q (v-d) [0,0,0,0,0,v,0,↑(v-d),↑(v-d)]) b.facts := by
  have fit := fits (show v-d < 2^64 by omega)
  refine loop_iff.mpr ⟨⟨⟨?_,Block.probe_array (by simp [loop]),fits small,Int.le_refl _,
    (decide_eq_true (show (v : Int) > 0 by omega)).symm,rfl⟩,Int.ofNat_sub step,fit⟩,rfl,fit⟩
  refine ⟨⟨⟨Block.probe_array (by simp [loop]),?_,?_⟩,?_⟩,rfl,?_⟩
  · change Word 64 0; unfold Word; decide
  · change Word 8 0; unfold Word; decide
  · exact Int.natCast_nonneg _
  · change Word 64 0; unfold Word; decide

theorem Shape.necessary (bound : q.Bounded) (valid : Valid q.goals) : q.Safe := by
  obtain ⟨helper,caller⟩ := ArrayCall.valid_append.mp valid
  obtain ⟨pos,src⟩ := (helper_iff bound).mp helper
  refine ⟨pos,src,?_⟩
  have h := bound.2.1
  unfold Shape.caller at caller
  cases f : q.form <;> rw [f] at h caller
  case branch l =>
    obtain ⟨gt,small⟩ := h
    obtain ⟨rows,post,_⟩ := (show _ ∧ _ ∧ _ from by
      simpa only [ArrayCall.valid_append,valid_cons] using caller)
    have facts := branch_facts (q := q) (show l-1 < l by omega) small
    obtain ⟨⟨first,gap,last,hi⟩,_⟩ := Block.reach bound rows (by simp [branch]) facts rfl rfl
    have done := post (sample q.n l 0 false) (holds_append.mpr ⟨holds_append.mpr
      ⟨inputs_iff.mpr (sample_input small),holds_one.mpr
        (show false = decide ((l : Int) < l) by simp)⟩,exit_join⟩)
    have size : (List.replicate q.n (0 : Int)).length = q.size := length_iff.mp done
    rw [List.length_replicate] at size
    exact ⟨first,gap,hi,size.symm,by omega⟩
  case loop l v d =>
    obtain ⟨_,small,gt,limit,_⟩ := h
    simp only [ArrayCall.valid_append,valid_cons,valid_nil,and_true] at caller
    obtain ⟨⟨⟨start,preserve,down,overflow⟩,rows⟩,post⟩ := caller
    have entry : (l : Int) ≤ v := start (sample q.n l 0 false)
      (init_iff.mpr (sample_init small (Nat.le_refl l)))
    have one : Holds (sample q.n 0 1 true) (cut q.n l v true) := cut_iff.mpr
      ⟨sample_init (by decide) (Nat.zero_le l),zeros q.n,fits (i := 1) (by decide),
        Int.ofNat_le.mpr gt,rfl,rfl⟩
    have sub : Word 64 (1 - ↑d) := (word_iff _ _ _).mp (overflow _ one)
    unfold Word at sub
    have facts := loop_facts (q := q) (l := l) gt limit (show d ≤ v by omega)
    obtain ⟨⟨first,gap,last,hi⟩,back⟩ := Block.reach bound rows (by simp [loop]) facts rfl rfl
    have both := holds_append.mpr ⟨facts,back⟩
    have rank : 0 ≤ (v : Int) ∧ (↑(v-d) : Int) < v :=
      down _ (holds_append.mpr ⟨both,holds_one.mpr (preserve _ both)⟩)
    have exit : Holds (sample q.n 0 0 false) (cut q.n l v false) := cut_iff.mpr
      ⟨sample_init (by decide) (Nat.zero_le l),zeros q.n,fits (i := 0) (by decide),
        Int.natCast_nonneg _,rfl,rfl⟩
    have size : (List.replicate q.n (0 : Int)).length = q.size := length_iff.mp (post _ exit)
    rw [List.length_replicate] at size
    exact ⟨first,gap,hi,size.symm,Int.ofNat_le.mp entry,by omega,by omega⟩
  case recur l d =>
    obtain ⟨gt,small,_⟩ := h
    simp only [ArrayCall.valid_append,valid_cons,valid_nil,and_true] at caller
    obtain ⟨⟨overflow,rows⟩,_,down,post⟩ := caller
    have one : Holds (sample q.n 1 0 true) (recTest q.n l) :=
      rec_iff.mpr ⟨⟨⟨sample_input (by decide),Int.ofNat_le.mpr gt⟩,rfl⟩,rfl⟩
    have sub : Word 64 (1 - ↑d) := (word_iff _ _ _).mp (overflow _ one)
    unfold Word at sub
    have facts := recur_facts (q := q) gt small (show d ≤ l by omega)
    obtain ⟨⟨first,gap,last,hi⟩,back⟩ := Block.reach bound rows (by simp [recur]) facts rfl rfl
    have rank : 0 ≤ (l : Int) ∧ (↑(l-d) : Int) < l :=
      down _ (holds_append.mpr ⟨facts,back⟩)
    have exit : Holds (sample q.n 0 0 false) (recStart q.n l) := holds_append.mpr
      ⟨holds_append.mpr ⟨inputs_iff.mpr (sample_input (by decide)),
        holds_one.mpr (Int.natCast_nonneg _)⟩,holds_one.mpr rfl⟩
    have done := post _ (holds_append.mpr ⟨exit,exit_join⟩)
    have size : (List.replicate q.n (0 : Int)).length = q.size := length_iff.mp done
    rw [List.length_replicate] at size
    exact ⟨first,gap,hi,size.symm,by omega,by omega⟩

theorem Shape.iff_safe (bound : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨Shape.necessary bound,Shape.sufficient bound⟩

end Makoto.S1.Cross
