import CrossCells
import CrossControl

/-! Total correctness for every permitted initial index and every schedule
of allocation outcomes. The final list is independent of fuel, and the
per-cell theorem determines both the written and the untouched bytes. -/
namespace Makoto.S1.Cross

variable {q : Shape} {s : Frame} {xs : List Value} {i : Nat} {x : Int} {grants : Grants}

theorem Shape.complete (bounded : q.Bounded) (safe : q.Safe)
    (base : s 0 = some (.array xs)) (cells : Cells q xs)
    (idx : s 1 = some (.num .usize i)) (arg : s 2 = some (.num .u8 x))
    (pre : requires i q.form) (free : q.Free (start q.form) s) :
    Complete q (start q.form) s i (q.run grants s) (q.output grants x i xs) := by
  have guard := safe.2.2.2.2.2.2
  unfold Shape.run Shape.output
  cases form : q.form with
  | branch limit =>
    rw [form] at guard free
    exact Shape.guarded_ok bounded safe base cells idx arg free guard
  | loop limit inv delta =>
    rw [form] at guard free pre
    change i ≤ limit at pre
    obtain ⟨entry,space,rfl⟩ := guard
    let t := setSlot s 3 (some (.num .usize i))
    have frame : Stable q 6 s t := Shape.Free.localSlot (dst := 6) free _ (by decide) (by decide)
    obtain ⟨out,done,array,keep⟩ := Shape.rounds_ok (s := t) (grants := grants) (k := i)
      bounded safe base cells (if_pos rfl) arg frame.free (by omega)
    refine ⟨out,?_,array,frame.trans keep⟩
    intro fuel enough
    simp only [Dynamic.init_copy ⟨6,0⟩ idx]
    exact done fuel enough
  | recur limit delta =>
    rw [form] at guard free pre
    change i ≤ limit at pre
    obtain ⟨space,rfl⟩ := guard
    exact Shape.descent_ok bounded safe base cells idx arg free (by omega)

def Shape.Correct (q : Shape) :=
  ∀ (grants : Grants) (s : Frame) (xs : List Value) (i : Nat) (x : Int),
    s 0 = some (.array xs) → Cells q xs →
    s 1 = some (.num .usize i) → s 2 = some (.num .u8 x) →
    requires i q.form → q.Free (start q.form) s →
    let ys := q.output grants x i xs
    Complete q (start q.form) s i (q.run grants s) ys ∧ Cells q ys ∧ ys.length = q.size ∧
      ∀ j, (q.writes grants i j → ys[j]? = q.byteAt ys x j) ∧
        (¬q.writes grants i j → ys[j]? = xs[j]?)

theorem Shape.correct (bounded : q.Bounded) (safe : q.Safe) : q.Correct := by
  intro grants s xs i x base cells idx arg pre free
  exact ⟨Shape.complete bounded safe base cells idx arg pre free,cells.output,
    cells.output.size.trans safe.2.2.2.2.2.1.symm,Shape.output_exact safe cells.size pre⟩

theorem Shape.Correct.initial_result (ok : q.Correct)
    (cells : Cells q xs) (pre : requires i q.form) :
    let ys := q.output grants x i xs
    Complete q (start q.form) (initial xs i x) i (q.run grants (initial xs i x)) ys ∧
      Cells q ys ∧ ys.length = q.size ∧
      ∀ j, (q.writes grants i j → ys[j]? = q.byteAt ys x j) ∧
        (¬q.writes grants i j → ys[j]? = xs[j]?) := by
  have lo : 2 < start q.form := by cases q.form <;> simp [start]
  exact ok grants (initial xs i x) xs i x rfl cells rfl rfl pre
    (fun _ => ⟨initial_free _ _ _ lo,initial_free _ _ _ (by omega)⟩)


/-- A slice read can propagate an earlier change several times. Its
ultimate source is an untouched input cell reached by repeated additions
of gap. A write from an ordinary argument or a box supplies x itself. -/
theorem Shape.Correct.origin (ok : q.Correct) (gap : 0 < q.gap)
    (cells : Cells q xs) (pre : requires i q.form) {j : Nat} {v : Value}
    (found : (q.output grants x i xs)[j]? = some v) :
    (∃ steps, ¬q.writes grants i (j + steps * q.gap) ∧ xs[j + steps * q.gap]? = some v) ∨
    ((∀ a b, q.source ≠ .get a b) ∧ v = .num .u8 x) := by
  have exactCells := (ok.initial_result (grants := grants) (x := x) cells pre).2.2.2
  let ys := q.output grants x i xs
  generalize distance : ys.length - j = d
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    by_cases hit : q.writes grants i j
    · have fromCell := ((exactCells j).1 hit).symm.trans found
      unfold Shape.byteAt at fromCell
      split at fromCell
      · have more : j + q.gap < ys.length := (List.getElem?_eq_some_iff.mp fromCell).choose
        rcases ih (ys.length - (j + q.gap)) (by omega) fromCell rfl with old | val
        · obtain ⟨steps,off,read⟩ := old
          left
          refine ⟨steps+1,?_⟩
          rw [Nat.succ_mul,show j + (steps * q.gap + q.gap) = j + q.gap + steps * q.gap by omega]
          exact ⟨off,read⟩
        · exact Or.inr val
      · rename_i other
        exact Or.inr ⟨other,(Option.some.inj fromCell).symm⟩
    · exact Or.inl ⟨0,by simpa using And.intro hit (((exactCells j).2 hit).symm.trans found)⟩

def Bytes (xs : List Value) := ∀ v ∈ xs, ∃ b : Int, v = .num .u8 b ∧ Ty.u8.Fits b

theorem Shape.Correct.byte_result (ok : q.Correct) (gap : 0 < q.gap)
    (size : xs.length = q.n) (bytes : Bytes xs) (small : Ty.u8.Fits x)
    (pre : requires i q.form) :
    let ys := q.output grants x i xs
    Complete q (start q.form) (initial xs i x) i (q.run grants (initial xs i x)) ys ∧
      ys.length = q.size ∧ Bytes ys := by
  have cells : Cells q xs := by
    refine ⟨size,?_,?_⟩ <;> intro v mem <;> obtain ⟨_,rfl,_⟩ := bytes v mem <;> rfl
  obtain ⟨done,_,len,_⟩ := ok.initial_result (x := x) (grants := grants) cells pre
  refine ⟨done,len,?_⟩
  intro v mem
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
  rcases ok.origin gap cells pre read with ⟨_,_,source⟩ | ⟨_,eq⟩
  · exact bytes v (List.mem_of_getElem? source)
  · exact ⟨x,eq,small⟩


namespace Controls

private def bytes (ns : List Int) := ns.map (Value.num .u8)

private def observe (form : Dynamic.Form) (src : ArrayCall.Source) (grants : Grants)
    (i fuel : Nat) : Option Value := do
  let q : Shape := ⟨4,form,1,1,4,0,4,src⟩
  let t ← q.run grants (initial (bytes [1,2,3,4]) i 9) fuel
  t 0

private def never : Grants := fun _ => false
private def even : Grants := fun i => i % 2 == 0

theorem guarded :
    observe (.branch 3) (.get 1 0) never 1 2 = some (.array (bytes [1,3,3,4])) ∧
    observe (.branch 3) (.value 2) never 3 4 = some (.array (bytes [1,2,3,4])) ∧
    observe (.branch 3) (.value 2) never 1 2 = some (.array (bytes [1,9,3,4])) := by
  exact ⟨rfl,rfl,rfl⟩

theorem propagate :
    observe (.loop 3 3 1) (.get 1 0) never 2 3 = some (.array (bytes [3,3,3,4])) ∧
    observe (.recur 3 1) (.get 1 0) never 3 4 = some (.array (bytes [4,4,4,4])) ∧
    observe (.loop 3 3 1) (.value 2) never 3 3 = none ∧
    observe (.recur 3 1) (.value 2) never 3 3 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem allocation :
    observe (.loop 3 3 1) (.take 3) even 3 4 = some (.array (bytes [9,2,9,4])) ∧
    observe (.recur 3 1) (.drop 2 3) even 3 4 = some (.array (bytes [9,2,9,4])) ∧
    observe (.recur 3 1) (.take 3) never 3 4 = some (.array (bytes [1,2,3,4])) := by
  exact ⟨rfl,rfl,rfl⟩

end Controls

end Makoto.S1.Cross
