import LoanCore

/-! Concrete locations reached through records, arrays and vectors.
A location records the actual element index, nominal record identity
and vector capacity at each step. Only the terminal projection can be
a range, as in `descend`. -/
namespace Makoto.S1.Loans.Nested
open Regions

inductive Node where
  | fields (id : Nat)
  | seq (cap : Option Nat)

def Node.wrap : Node → List Value → Value
  | .fields id, xs => .record id xs
  | .seq cap, xs => pack cap xs

theorem Node.children (k : Node) (xs : List Value) :
    Dynamic.children (k.wrap xs) = xs := by
  cases k with
  | fields => rfl
  | seq c => cases c <;> rfl

theorem Node.inject {k m : Node} {xs ys : List Value} (eq : k.wrap xs = m.wrap ys) :
    k = m ∧ xs = ys := by
  cases k <;> cases m
  · simp [Node.wrap] at eq ⊢; exact eq
  · rename_i _ c; cases c <;> contradiction
  · rename_i c _; cases c <;> contradiction
  · obtain ⟨rfl,rfl⟩ := pack_inj eq
    exact ⟨rfl,rfl⟩

inductive Path where
  | here
  | child (head : Node) (i : Nat) (tail : Path)
  | window (cap : Option Nat) (lo hi : Nat)

def Path.Width : Path → Value → Prop
  | .here, _ => True
  | .child _ _ q, x => q.Width x
  | .window _ l h, x => ∃ ys, x = .array ys ∧ ys.length = h-l

def Path.put : Path → Value → Value → Value
  | .here, _, y => y
  | .child k i p, v, y =>
    let xs := Dynamic.children v
    k.wrap (xs.set i (p.put (xs[i]?.getD .unit) y))
  | .window c l h, v, y =>
    let xs := Dynamic.children v
    pack c (xs.take l ++ Dynamic.children y ++ xs.drop h)

/-- The raw projections and dynamic slots which justify a concrete path. -/
inductive Linked (s : Frame) : List Proj → Path → Prop
  | here : Linked s [] .here
  | field {i id ps p} : Linked s ps p →
      Linked s (.field i :: ps) (.child (.fields id) i p)
  | index {slot i cap ps p} : Makoto.S1.index s slot = some i → Linked s ps p →
      Linked s (.index slot :: ps) (.child (.seq cap) i p)
  | range {a b l h cap} : Makoto.S1.index s a = some l → Makoto.S1.index s b = some h →
      Linked s [.range a b] (.window cap l h)

/-- Every ancestor has the right form. Indices and both range endpoints
are checked against the current list, independent of the replacement. -/
inductive At : Path → Value → Value → Prop
  | here {v} : At .here v v
  | child {xs : List Value} {k i p v x} : xs[i]? = some v → At p v x →
      At (.child k i p) (k.wrap xs) x
  | window {xs : List Value} {c l h} : l ≤ h → h ≤ xs.length →
      At (.window c l h) ((Node.seq c).wrap xs) (.array ((xs.drop l).take (h-l)))

variable {p q : Path} {i j l h : Nat} {k m : Node} {xs ys : List Value}
  {v w x y : Value} {c : Option Nat}

theorem child_put (got : xs[i]? = some v) :
    (Path.child k i p).put (k.wrap xs) y = k.wrap (xs.set i (p.put v y)) := by
  simp [Path.put,k.children,got]

theorem window_put (c : Option Nat) (xs ys : List Value) (l h : Nat) :
    (Path.window c l h).put ((Node.seq c).wrap xs) (.array ys) =
      (Node.seq c).wrap (xs.take l ++ ys ++ xs.drop h) := by
  rw [Path.put,Node.children]
  rfl

theorem At.width (found : At p v x) : p.Width x := by
  induction found with
  | here => trivial
  | child _ _ ih => exact ih
  | window _ _ =>
    refine ⟨_,rfl,?_⟩
    simp only [List.length_take,List.length_drop]
    omega

theorem At.written (found : At p v x) (size : p.Width y) :
    At p (p.put v y) y := by
  induction found with
  | here => exact .here
  | child old _ ih =>
    rw [child_put old]
    exact .child (List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1) (ih size)
  | @window xs c l h ord hi =>
    obtain ⟨ys,rfl,len⟩ := size
    rw [window_put]
    have start : (xs.take l).length = l := by simp; omega
    have take : (((xs.take l ++ ys ++ xs.drop h).drop l).take (h-l)) = ys := by
      rw [List.append_assoc,List.drop_append_of_le_length (by omega : l ≤ (xs.take l).length)]
      rw [List.drop_eq_nil_of_le (by omega),List.nil_append,← len,List.take_left]
    rw [← show Value.array ((xs.take l ++ ys ++ xs.drop h).drop l |>.take (h-l)) = .array ys
        from congrArg Value.array take] -- only the readback value
    exact .window ord (by rw [(splice_frame ord hi len).1]; exact hi)

def Path.Apart : Path → Path → Prop
  | .child _ i p, .child _ j q => i ≠ j ∨ p.Apart q
  | .child _ i _, .window _ l h | .window _ l h, .child _ i _ => i < l ∨ h ≤ i
  | .window _ a b, .window _ l h => a = b ∨ l = h ∨ b ≤ l ∨ h ≤ a
  | _, _ => False

theorem Path.Apart.symm (dis : p.Apart q) : q.Apart p := by
  induction p generalizing q with
  | here => cases q <;> contradiction
  | window =>
    cases q with
    | here => contradiction
    | child => exact dis
    | window => simp only [Path.Apart] at *; omega
  | child _ _ _ ih =>
    cases q with
    | here => contradiction
    | window => exact dis
    | child => exact Or.imp Ne.symm ih dis

variable {s : Frame} {ps qs : List Proj}

private theorem apart_index {a b z : Nat} (slot : index s z = some i)
    (lo : index s a = some l) (hi : index s b = some h)
    (ok : separate s (.index z :: ps) [.range a b] = true) : i < l ∨ h ≤ i := by
  change (match index s z,index s a,index s b with
    | some n,some u,some v => decide (n < u) || decide (v ≤ n)
    | _,_,_ => false) = true at ok
  simpa [slot,lo,hi] using ok

theorem Linked.apart (a : Linked s ps p) (b : Linked s qs q)
    (ok : separate s ps qs = true) : p.Apart q := by
  induction a generalizing qs q with
  | here => cases b <;> contradiction
  | field _ ih =>
    cases b with
    | field tail =>
      simp [separate] at ok
      exact Or.imp_right (ih tail) ok
    | _ => contradiction
  | @index slot i _ _ _ left _ ih =>
    cases b with
    | @index other j _ _ _ right tail =>
      by_cases eq : slot = other
      · subst other
        exact .inr (ih tail (by simpa [separate] using ok))
      · exact .inl (by simpa [separate,eq,left,right] using ok)
    | range lo hi => exact apart_index left lo hi ok
    | _ => contradiction
  | range lo hi =>
    cases b with
    | index idx _ => exact apart_index (ps := []) idx lo hi ok
    | range low high =>
      simp [separate,lo,hi,low,high] at ok
      simp only [Path.Apart]
      omega
    | _ => contradiction

end Makoto.S1.Loans.Nested
