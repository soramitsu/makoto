import ChainControl
import ChainEffects
import ChainExamples

/-! Exact effects for every allocation schedule. Every output byte at j
comes from an input at j or the moved box payload. A cell outside the
granted writes retains its own value. -/
namespace Makoto.S1.Chain

variable {q : Shape} {s : Frame} {a : Roots} {i : Nat} {x : Int} {grants : Grants}

theorem Shape.complete (bounded : q.Bounded) (safe : q.Safe) (base : State q.sizes s a)
    (idx : s 3 = some (.num .usize i)) (arg : s 4 = some (.num .u8 x))
    (free : Vacant s (start q.form) q.calls) (pre : requires i q.form) :
    Complete q (start q.form) s i (q.run grants s) (q.output grants i x a) := by
  have caps := safe.2.2.2.2
  unfold Shape.run Shape.output
  cases form : q.form with
  | branch limit =>
    rw [form] at free
    exact Shape.guarded_ok bounded safe base idx arg free (by simp [Shape.limit,form])
  | loop limit inv delta =>
    rw [form] at caps pre free
    change Vacant s 8 q.calls at free
    change i ≤ limit at pre
    obtain ⟨entry,rfl⟩ := caps
    let t := setSlot s 5 (some (.num .usize i))
    have frame : Stable 5 (8 + 8 * q.calls.length) s t := Stable.slot _ _ (by decide) (by omega)
    have state : State q.sizes t a := base.slot _ (by decide)
    have cap : i ≤ q.limit := by simp only [Shape.limit,form]; exact Nat.le_trans pre entry
    obtain ⟨out,done,arrays,keep,clear,temps⟩ := Shape.rounds_ok (k := i) (grants := grants)
      bounded safe state (if_pos rfl) arg (free.slot _ (by decide)) cap
    refine ⟨out,?_,arrays,frame.trans keep,clear,
      (ScalarTemps.slot s 5 (.num .usize i)).trans temps⟩
    intro fuel enough
    simp only [Dynamic.init_copy ⟨6,0⟩ idx]
    exact done fuel enough
  | recur limit delta =>
    rw [form] at caps pre free
    change delta = 1 at caps
    subst delta
    exact Shape.descent_ok bounded safe base idx arg free (by simp only [Shape.limit,form]; exact pre)

def Shape.Correct (q : Shape) :=
  ∀ (grants : Grants) (s : Frame) (a : Roots) (i : Nat) (x : Int), State q.sizes s a →
    s 3 = some (.num .usize i) → s 4 = some (.num .u8 x) →
    Vacant s (start q.form) q.calls → requires i q.form →
    let b := q.output grants i x a
    Complete q (start q.form) s i (q.run grants s) b ∧
      (b 0).length = q.sizeP ∧ (b 1).length = q.sizeQ ∧ (b 2).length = q.sizeR ∧ Origin x a b ∧
      ∀ r j, ¬q.writes grants i r j → (b r)[j]? = (a r)[j]?

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro grants s a i x base idx arg free pre
  have source := Shape.output_origin (grants := grants) (x := x) bounded safe base.size pre
  exact ⟨Shape.complete bounded safe base idx arg free pre,
    (source.size 0).trans ((base.size 0 (by decide)).trans safe.1.symm),
    (source.size 1).trans ((base.size 1 (by decide)).trans safe.2.1.symm),
    (source.size 2).trans ((base.size 2 (by decide)).trans safe.2.2.1.symm),
    source,fun _ _ off => Shape.output_off off⟩

def Bytes (xs : List Value) := ∀ v ∈ xs, ∃ b : Int, v = .num .u8 b ∧ Ty.u8.Fits b

theorem Shape.Correct.byte_result (ok : q.Correct)
    (len : ∀ r, r < 3 → (a r).length = q.sizes r) (bytes : ∀ r, r < 3 → Bytes (a r))
    (small : Ty.u8.Fits x) (pre : requires i q.form) :
    let b := q.output grants i x a
    let input := initial a i x
    Complete q (start q.form) input i (q.run grants input) b ∧
      (b 0).length = q.sizeP ∧ (b 1).length = q.sizeQ ∧ (b 2).length = q.sizeR ∧
      ∀ r, r < 3 → Bytes (b r) := by
  have base : State q.sizes (initial a i x) a := by
    refine ⟨initial_roots _ _ _,len,?_,?_⟩ <;> intro r lt v mem <;>
      obtain ⟨_,rfl,_⟩ := bytes r lt v mem <;> rfl
  have later : 4 < start q.form := by cases q.form <;> simp [start]
  obtain ⟨done,lenP,lenQ,lenR,origin,_⟩ := ok grants _ _ _ _ base rfl rfl
    (initial_vacant _ _ _ later) pre
  refine ⟨done,lenP,lenQ,lenR,?_⟩
  intro r lt v mem
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  rcases origin.source r lt j v get with arg | ⟨u,src,old⟩
  · exact ⟨x,arg,small⟩
  · exact bytes u src v (List.mem_iff_getElem?.mpr ⟨j,old⟩)

end Makoto.S1.Chain
