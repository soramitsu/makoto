import NestedLoanPaths

/-! A nested replacement re-reads every ancestor. At the first different
step, the existing one-level part operations separate the two edits.
Above that step, two edits to the same child commute by induction. -/
namespace Makoto.S1.Loans.Nested
open Regions
variable {p q : Path} {i j l h a b : Nat} {k m : Node} {xs ys zs : List Value}
  {v w x y u z : Value} {c d : Option Nat}

theorem At.extractChild (found : At (.child k i p) v x) :
    ∃ xs : List Value, v = k.wrap xs ∧ ∃ t, xs[i]? = some t ∧ At p t x := by
  cases found
  exact ⟨_,rfl,_,by assumption,by assumption⟩

theorem At.slice (found : At (.window c l h) v x) :
    ∃ xs : List Value, v = (Node.seq c).wrap xs ∧ l ≤ h ∧ h ≤ xs.length ∧
      x = .array ((xs.drop l).take (h-l)) := by
  cases found
  exact ⟨_,rfl,by assumption,by assumption,rfl⟩

private theorem untouched (same : ∀ n, l ≤ n → n < h → ys[n]? = xs[n]?) :
    (ys.drop l).take (h-l) = (xs.drop l).take (h-l) := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < h-l
  · simp only [List.getElem?_take_of_lt hn,List.getElem?_drop]
    exact same (l+n) (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]

theorem At.kept (read : At p v x) (write : At q v y)
    (dis : p.Apart q) (size : q.Width z) : At p (q.put v z) x := by
  induction p generalizing q v with
  | here => cases q <;> contradiction
  | child k i p ih =>
    obtain ⟨xs,rfl,t,old,sub⟩ := read.extractChild
    cases q with
    | here => contradiction
    | child m j q =>
      obtain ⟨ys,eq,r,other,tail⟩ := write.extractChild
      obtain ⟨rfl,rfl⟩ := Node.inject eq
      rw [child_put other]
      by_cases ne : i = j
      · subst j
        cases old.symm.trans other
        exact .child (List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1)
          (ih sub tail (Or.resolve_left dis (by simp)) size)
      · exact .child ((List.getElem?_set_ne (Ne.symm ne)).trans old) sub
    | window c a b =>
      obtain ⟨ys,eq,ord,hi,_⟩ := write.slice
      obtain ⟨rfl,rfl⟩ := Node.inject eq
      obtain ⟨zs,rfl,len⟩ := size
      rw [window_put]
      exact .child (((splice_frame ord hi len).2 i dis).trans old) sub
  | window c l h =>
    obtain ⟨xs,rfl,ord,hi,rfl⟩ := read.slice
    cases q with
    | here => contradiction
    | child m j q =>
      obtain ⟨ys,eq,r,other,_⟩ := write.extractChild
      obtain ⟨rfl,rfl⟩ := Node.inject eq
      rw [child_put other]
      have same : ((xs.set j (q.put r z)).drop l).take (h-l) = (xs.drop l).take (h-l) := by
        apply untouched
        intro n lo high
        simp only [Path.Apart] at dis
        exact List.getElem?_set_ne (by omega)
      rw [← same]
      exact .window ord (by simpa using hi)
    | window d a b =>
      obtain ⟨ys,eq,low,high,_⟩ := write.slice
      obtain ⟨rfl,rfl⟩ := pack_inj eq
      obtain ⟨zs,rfl,len⟩ := size
      rw [window_put]
      have frame := splice_frame low high len
      have same : ((xs.take a ++ zs ++ xs.drop b).drop l).take (h-l) =
          (xs.drop l).take (h-l) := by
        apply untouched
        intro n j k
        exact frame.2 n (by simp only [Path.Apart] at dis; omega)
      rw [← same]
      exact .window ord (by rw [frame.1]; exact hi)

private theorem parts {r s : Part} (sized : r.Sized) (ord : r.lo ≤ r.hi) (fit : r.hi ≤ xs.length)
    (sized' : s.Sized) (ord' : s.lo ≤ s.hi) (fit' : s.hi ≤ xs.length)
    (apart : ∀ i, r.lo ≤ i → i < r.hi → ¬(s.lo ≤ i ∧ i < s.hi)) :
    r.put (s.put xs) = s.put (r.put xs) := by
  have first : r.hi ≤ (s.put xs).length := by rw [s.put_length sized' ord' fit']; exact fit
  have second : s.hi ≤ (r.put xs).length := by rw [r.put_length sized ord fit]; exact fit'
  apply List.ext_getElem?
  intro k
  by_cases left : r.lo ≤ k ∧ k < r.hi
  · rw [r.put_inside sized ord first left.1 left.2,
      s.put_outside sized' ord' second (apart k left.1 left.2),
      r.put_inside sized ord fit left.1 left.2]
  rw [r.put_outside sized ord first left]
  by_cases right : s.lo ≤ k ∧ k < s.hi
  · rw [s.put_inside sized' ord' fit' right.1 right.2,
      s.put_inside sized' ord' second right.1 right.2]
  rw [s.put_outside sized' ord' fit' right,s.put_outside sized' ord' second right,
      r.put_outside sized ord fit left]

private theorem childWindow (read : At (.child k i p) v x) (write : At (.window c a b) v y)
    (dis : i < a ∨ b ≤ i) (size : (Path.window c a b).Width z) :
    (Path.child k i p).put ((Path.window c a b).put v z) u =
      (Path.window c a b).put ((Path.child k i p).put v u) z := by
  obtain ⟨xs,rfl,t,old,_⟩ := read.extractChild
  obtain ⟨ys,eq,low,high,_⟩ := write.slice
  obtain ⟨rfl,rfl⟩ := Node.inject eq
  obtain ⟨zs,rfl,len⟩ := size
  rw [window_put,child_put (((splice_frame low high len).2 i dis).trans old),child_put old,
    window_put]
  apply congrArg (Node.seq c).wrap
  exact parts (r := .element 0 i (p.put t u)) (s := .window 0 0 a b zs)
    trivial (Nat.le_succ _) (List.getElem?_eq_some_iff.mp old).1 len low high
    (by simp only [Part.lo,Part.hi]; omega)

theorem At.commute (left : At p v x) (right : At q v y)
    (dis : p.Apart q) (one : p.Width u) (two : q.Width z) :
    p.put (q.put v z) u = q.put (p.put v u) z := by
  induction p generalizing q v with
  | here => cases q <;> contradiction
  | child k i p ih =>
    cases q with
    | here => contradiction
    | window => exact childWindow left right dis two
    | child m j q =>
      obtain ⟨xs,rfl,t,old,sub⟩ := left.extractChild
      obtain ⟨ys,eq,r,other,tail⟩ := right.extractChild
      obtain ⟨rfl,rfl⟩ := Node.inject eq
      rw [child_put old,child_put other]
      have hi := (List.getElem?_eq_some_iff.mp old).1
      by_cases same : i = j
      · subst j
        cases old.symm.trans other
        rw [child_put (List.getElem?_set_self hi),child_put (List.getElem?_set_self hi),
          List.set_set,List.set_set,ih sub tail (Or.resolve_left dis (by simp)) one two]
      · rw [child_put ((List.getElem?_set_ne (Ne.symm same)).trans old),
          child_put ((List.getElem?_set_ne same).trans other)]
        apply congrArg k.wrap
        exact parts (r := .element 0 i (p.put t u)) (s := .element 0 j (q.put r z))
          trivial (Nat.le_succ _) hi trivial (Nat.le_succ _)
          (List.getElem?_eq_some_iff.mp other).1 (by simp only [Part.lo,Part.hi]; omega)
  | window c l h =>
    cases q with
    | here => contradiction
    | child => exact (childWindow right left dis one).symm
    | window d a b =>
      obtain ⟨xs,rfl,low,high,_⟩ := left.slice
      obtain ⟨ys,eq,lo,hi,_⟩ := right.slice
      obtain ⟨rfl,rfl⟩ := pack_inj eq
      obtain ⟨us,rfl,len⟩ := one
      obtain ⟨zs,rfl,size⟩ := two
      rw [window_put,window_put,window_put,window_put]
      apply congrArg (Node.seq c).wrap
      exact parts (r := .window 0 0 l h us) (s := .window 0 0 a b zs)
        len low high size lo hi (by simp only [Path.Apart] at dis; simp only [Part.lo,Part.hi]; omega)

end Makoto.S1.Loans.Nested
