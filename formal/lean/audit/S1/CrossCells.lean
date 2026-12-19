import CrossRun

/-! An exact final-state description. In a descending traversal, a read
at offset gap sees the final byte at that position. It may already have
been written by a larger counter. Failed allocations leave their own
destination byte untouched. -/
namespace Makoto.S1.Cross

def Shape.enabled (q : Shape) (grants : Grants) (j : Nat) : Prop :=
  ¬(q.boxed && !grants j) = true

def visits (i j : Nat) : Dynamic.Form → Prop
  | .branch l => i < l ∧ j = i
  | .loop .. | .recur .. => j < i

def Shape.writes (q : Shape) (grants : Grants) (i j : Nat) :=
  visits i j q.form ∧ q.enabled grants j

def Shape.byteAt (q : Shape) (ys : List Value) (x : Int) (j : Nat) : Option Value :=
  match q.source with
  | .get .. => ys[j+q.gap]?
  | _ => some (.num .u8 x)

variable {q : Shape} {grants : Grants} {xs ys : List Value} {x : Int} {i j k : Nat}

theorem Shape.changed_off (off : i ≠ j) :
    (q.changed xs i x (grants i))[j]? = xs[j]? := by
  unfold changed
  split
  · rfl
  · exact List.getElem?_set_ne off

private theorem target (pos : 0 < q.gap) (inside : i + q.gap < xs.length)
    (here : ys[i]? = (q.changed xs i x (grants i))[i]?)
    (later : ys[i+q.gap]? = xs[i+q.gap]?) :
    (q.enabled grants i → ys[i]? = q.byteAt ys x i) ∧
      (¬q.enabled grants i → ys[i]? = xs[i]?) := by
  unfold Shape.enabled
  rw [here,Shape.changed]
  constructor
  · intro on
    rw [if_neg on,List.getElem?_set_self (by omega)]
    cases src : q.source <;> simp [Shape.byteAt,Shape.payload,src,later,
      List.getElem?_eq_getElem inside]
  · intro off
    rw [if_pos (Classical.not_not.mp off)]

theorem Shape.sweep_exact (pos : 0 < q.gap) (cap : k + q.gap ≤ xs.length) :
    let ys := q.sweep grants x k xs
    ∀ j, (j < k ∧ q.enabled grants j → ys[j]? = q.byteAt ys x j) ∧
      (¬(j < k ∧ q.enabled grants j) → ys[j]? = xs[j]?) := by
  induction k generalizing xs with
  | zero => simp [Shape.sweep]
  | succ k ih =>
    let next := q.changed xs k x (grants k)
    let ys := q.sweep grants x k next
    have tail := ih (xs := next) (by unfold next; rw [Shape.changed_length]; omega)
    intro _ j
    by_cases eq : j = k
    · subst j
      have here : ys[k]? = next[k]? := (tail k).2 (by simp)
      have later : ys[k+q.gap]? = xs[k+q.gap]? :=
        ((tail (k+q.gap)).2 (fun hit => by omega)).trans (Shape.changed_off (by omega))
      simpa only [Nat.lt_succ_self,true_and] using target pos (by omega) here later
    · constructor
      · intro hit
        exact (tail j).1 ⟨by omega,hit.2⟩
      · intro miss
        exact ((tail j).2 (fun hit => miss ⟨by omega,hit.2⟩)).trans (Shape.changed_off (Ne.symm eq))

private theorem single (pos : 0 < q.gap) (inside : i + q.gap < xs.length) :
    let ys := q.changed xs i x (grants i)
    ∀ j, (j = i ∧ q.enabled grants j → ys[j]? = q.byteAt ys x j) ∧
      (¬(j = i ∧ q.enabled grants j) → ys[j]? = xs[j]?) := by
  intro ys j
  by_cases same : j = i
  · subst j
    simp only [true_and]
    exact target pos inside rfl (Shape.changed_off (by omega))
  · exact ⟨fun hit => False.elim (same hit.1),fun _ => Shape.changed_off (Ne.symm same)⟩

theorem Shape.output_exact (safe : q.Safe) (size : xs.length = q.n) (pre : requires i q.form) :
    let ys := q.output grants x i xs
    ∀ j, (q.writes grants i j → ys[j]? = q.byteAt ys x j) ∧
      (¬q.writes grants i j → ys[j]? = xs[j]?) := by
  obtain ⟨_,_,first,gap,bound,_,guard⟩ := safe
  have pos := Nat.lt_of_lt_of_le first gap
  unfold Shape.output Shape.writes
  cases form : q.form with
  | branch l =>
    rw [form] at guard
    by_cases taken : i < l
    · simp only [visits,taken,if_true,true_and]
      exact single pos (by omega)
    · simp [visits,taken]
  | loop l v d =>
    rw [form] at guard pre
    change i ≤ l at pre
    exact Shape.sweep_exact pos (by omega)
  | recur l d =>
    rw [form] at guard pre
    change i ≤ l at pre
    exact Shape.sweep_exact pos (by omega)

end Makoto.S1.Cross
