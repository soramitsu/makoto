import MultiControl
import MultiEffects

/-! Total correctness across multiple ordered sites, from any input frame.
Each cell of either result comes from the input arrays or the byte
argument. Cells outside the reached writes retain their original values. -/
namespace Makoto.S1.Multi

variable {q : Shape} {s : Frame} {a : Roots} {i : Nat} {x : Int}

theorem Shape.complete (bounded : q.Bounded) (safe : q.Safe) (base : State q.n q.m s a)
    (idx : s 2 = some (.num .usize i)) (arg : s 3 = some (.num .u8 x))
    (pre : requires i q.form) :
    Complete q (start q.form) s i (q.run s) (q.output i x a) := by
  have caps := safe.2.2.2
  unfold Shape.run Shape.output
  cases form : q.form with
  | branch limit =>
    rw [form] at caps
    exact Shape.guarded_ok bounded safe base idx arg caps
  | loop limit inv delta =>
    rw [form] at caps pre
    change i ≤ limit at pre
    obtain ⟨entry,left,right,rfl⟩ := caps
    let t := setSlot s 4 (some (.num .usize i))
    have frame : Stable 4 (7 + q.code.temps) s t := Stable.slot _ _ (by decide) (by omega)
    have state : State q.n q.m t a := base.slot _ (by decide)
    obtain ⟨out,done,arrays,keep⟩ := Shape.rounds_ok (k := i)
      bounded safe state (if_pos rfl) arg (by omega) (by omega)
    refine ⟨out,?_,arrays,frame.trans keep⟩
    intro fuel enough
    simp only [Dynamic.init_copy ⟨6,0⟩ idx]
    exact done fuel enough
  | recur limit delta =>
    rw [form] at caps pre
    change i ≤ limit at pre
    obtain ⟨left,right,rfl⟩ := caps
    exact Shape.descent_ok bounded safe base idx arg (by omega) (by omega)

def Shape.Correct (q : Shape) :=
  ∀ (s : Frame) (a : Roots) (i : Nat) (x : Int), State q.n q.m s a →
    s 2 = some (.num .usize i) → s 3 = some (.num .u8 x) → requires i q.form →
    let b := q.output i x a
    Complete q (start q.form) s i (q.run s) b ∧
      b.1.length = q.sizeP ∧ b.2.length = q.sizeQ ∧ Origin x a b ∧
      ∀ second j, ¬q.writes second i j → (root second b)[j]? = (root second a)[j]?

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro s a i x base idx arg pre
  have source := Shape.output_origin (x := x) safe base.left.size base.right.size pre
  exact ⟨Shape.complete bounded safe base idx arg pre,
    source.left.trans (base.left.size.trans safe.1.symm),
    source.right.trans (base.right.size.trans safe.2.1.symm),
    source,fun _ _ off => Shape.output_off off⟩

theorem Shape.Correct.initial_result (ok : q.Correct) (left : Cells q.n a.1)
    (right : Cells q.m a.2) (pre : requires i q.form) :
    let b := q.output i x a
    let input := initial a.1 a.2 i x
    Complete q (start q.form) input i (q.run input) b ∧
      b.1.length = q.sizeP ∧ b.2.length = q.sizeQ ∧ Origin x a b ∧
      ∀ second j, ¬q.writes second i j → (root second b)[j]? = (root second a)[j]? :=
  ok (initial a.1 a.2 i x) a i x ⟨rfl,rfl,left,right⟩ rfl rfl pre

def Bytes (xs : List Value) := ∀ v ∈ xs, ∃ b : Int, v = .num .u8 b ∧ Ty.u8.Fits b

theorem Bytes.cells {xs : List Value} {n : Nat} (bytes : Bytes xs) (size : xs.length = n) :
    Cells n xs := by
  refine ⟨size,?_,?_⟩ <;> intro v mem <;> obtain ⟨_,rfl,_⟩ := bytes v mem <;> rfl

theorem Shape.Correct.byte_result (ok : q.Correct)
    (p : a.1.length = q.n) (r : a.2.length = q.m) (left : Bytes a.1) (right : Bytes a.2)
    (small : Ty.u8.Fits x) (pre : requires i q.form) :
    let b := q.output i x a
    let input := initial a.1 a.2 i x
    Complete q (start q.form) input i (q.run input) b ∧
      b.1.length = q.sizeP ∧ b.2.length = q.sizeQ ∧ Bytes b.1 ∧ Bytes b.2 := by
  obtain ⟨done,lenP,lenQ,origin,_⟩ := ok.initial_result (x := x) (a := a)
    (left.cells p) (right.cells r) pre
  have all : Bytes ((q.output i x a).1 ++ (q.output i x a).2) := by
    intro v mem
    rcases origin.source v mem with old | value
    · exact (List.mem_append.mp old).elim (left v) (right v)
    · exact ⟨x,value,small⟩
  exact ⟨done,lenP,lenQ,fun v mem => all v (List.mem_append_left _ mem),
    fun v mem => all v (List.mem_append_right _ mem)⟩

namespace Controls

/-- Site 1 transfers q[k] to p[k]. When k = 0, the nested site 2
copies that result to q[2] and changes p[k] again. The final site 3
runs on both edges and sends the latest p[k] to q[0]. -/
private def program (form : Dynamic.Form) : Shape :=
  ⟨4,3,form,
    .guard 2 (.guard 1 (.call true (some 2) .done) .done) (.call true (some 0) .done),
    4,3⟩

private def array (ns : List Int) := Value.array (ns.map (Value.num .u8))

private def observe (form : Dynamic.Form) (i fuel : Nat) : Option (Value × Value) := do
  let s := initial ([1,2,3,4].map (Value.num .u8)) ([5,6,7].map (Value.num .u8)) i 9
  let t ← (program form).run s fuel
  return (← t 0, ← t 1)

theorem guarded :
    observe (.branch 3) 0 1 = some (array [9,2,3,4],array [9,6,5]) ∧
    observe (.branch 3) 1 2 = some (array [1,9,3,4],array [6,9,7]) ∧
    observe (.branch 3) 2 3 = some (array [1,2,9,4],array [7,6,9]) ∧
    observe (.branch 3) 3 4 = some (array [1,2,3,4],array [5,6,7]) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The value 6 in q[2] originated in q[1] at the previous cut. It
passed through p[1], q[0] and p[0] before the nested transfer. -/
theorem propagate :
    observe (.loop 3 3 1) 3 4 = some (array [9,9,9,4],array [9,9,6]) ∧
    observe (.recur 3 1) 3 4 = some (array [9,9,9,4],array [9,9,6]) ∧
    observe (.loop 3 3 1) 3 3 = none ∧
    observe (.recur 3 1) 3 3 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Controls

end Makoto.S1.Multi
