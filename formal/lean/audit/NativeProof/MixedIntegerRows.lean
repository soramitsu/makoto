import audit.NativeProof.BinderTrace
namespace NativeProof.MixedInteger
open ScalarDag

inductive Op where | add | sub | mul deriving DecidableEq

def math : Op → Int → Int → Int | .add => (·+·) | .sub => (·-·) | .mul => (·*·)

def scale (a : List Int) (z : Int) := mapChecked (fun x => i128 (x*z)) a

def binary : Op → List Int → List Int → Option (List Int)
  | .add,a,b => zipChecked (fun x y => i128 (x+y)) a b
  | .sub,a,b => zipChecked (fun x y => i128 (x-y)) a b
  | .mul,a,b =>
    if a.tail.all (· == 0) then scale b (getRow a 0)
    else if b.tail.all (· == 0) then scale a (getRow b 0) else none

theorem scale_ok (a out : List Int) (z : Int) (ok : scale a z = some out) :
    out.length = a.length ∧ ∀ xs, value (getRow out) xs = z * value (getRow a) xs := by
  have mapped {a b : List Int} {f : Int → Option Int} (h : mapChecked f a = some b) :
      b.length = a.length := by
    induction a generalizing b with
    | nil => cases h; rfl
    | cons x xs ih =>
      simp only [mapChecked,bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,ys,tail,eq⟩ := h
      cases eq; simp [ih tail]
  exact ⟨mapped ok, fun xs => by rw [checked_scale _ _ _ ok,val_times]⟩

private theorem zip_length {f : Int → Int → Option Int} {a b r : List Int}
    (same : a.length = b.length) (h : zipChecked f a b = some r) : r.length = a.length := by
  induction a generalizing b r with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [zipChecked,bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,rs,tail,eq⟩ := h
      cases eq; simp [ih (by simpa using same) tail]

private theorem flat_all (a : List Int) (zero : a.tail.all (· == 0)) (xs : List Int) :
    value (getRow a) xs = getRow a 0 := by
  apply flat_value
  simp only [flat,List.all_eq_true,List.mem_range,beq_iff_eq]
  intro i _
  cases a with
  | nil => simp [getRow]
  | cons c a =>
    simp only [List.tail_cons,List.all_eq_true,beq_iff_eq] at zero
    cases h : a[i]? with
    | none => simp [getRow,h]
    | some y => simp [getRow,h,zero y (List.mem_of_getElem? h)]

theorem binary_ok (op : Op) (a b out : List Int) (same : a.length = b.length)
    (ok : binary op a b = some out) :
    out.length = a.length ∧ ∀ xs, value (getRow out) xs = math op (value (getRow a) xs) (value (getRow b) xs) := by
  cases op with
  | add =>
    refine ⟨zip_length same ok,fun xs => ?_⟩
    rw [checked_combine _ _ _ (·+·) (by rfl) same ok]
    exact val_plus _ _ _
  | sub =>
    refine ⟨zip_length same ok,fun xs => ?_⟩
    rw [checked_combine _ _ _ (·-·) (by rfl) same ok]
    have eq : (fun j => getRow a j - getRow b j) = ScalarDag.minus (getRow a) (getRow b) := by
      funext j; simp [ScalarDag.minus,ScalarDag.plus,ScalarDag.times,Int.sub_eq_add_neg]
    rw [eq]; exact val_minus _ _ _
  | mul =>
    simp only [binary] at ok
    split at ok
    next zero =>
      obtain ⟨len,val⟩ := scale_ok _ _ _ ok
      exact ⟨len.trans same.symm, fun xs => by rw [val,math,flat_all _ zero xs]⟩
    next =>
      split at ok
      next zero =>
        obtain ⟨len,val⟩ := scale_ok _ _ _ ok
        exact ⟨len,fun xs => by rw [val,math,flat_all _ zero xs,Int.mul_comm]⟩
      next => contradiction

theorem checked_literal (z n : Int) (ok : i128 z = some n) : n=z := by
  unfold i128 at ok; split at ok <;> simp_all

def literal (width : Nat) (n : Int) := n :: List.replicate (width-1) 0

theorem const_value (width : Nat) (n : Int) (xs : List Int) : value (getRow (literal width n)) xs = n := by
  rw [flat_all _ (by simp [literal]) xs]; rfl

private theorem dot_append_one (r : Row) (xs : List Int) (off : Nat) (z : Int) :
    dot r off (xs ++ [z]) = dot r off xs + r (off + xs.length)*z := by
  induction xs generalizing off with
  | nil => simp [dot]
  | cons x xs ih =>
    simp only [List.cons_append,dot,List.length_cons]
    rw [ih]
    have idx : off+1+xs.length=off+(xs.length+1) := by omega
    rw [idx]; omega

/-- Any affine row whose source value is independent of all future coordinates
has a zero coefficient at each of those coordinates. -/
theorem unused_zero (r : Row) (base : List Int) (z : Int)
    (constant : ∀ more, value r (base ++ more) = z) :
    ∀ j, base.length < j → r j = 0 := by
  intro j after
  let before := List.replicate (j-base.length-1) (0:Int)
  have a := constant (before ++ [1])
  have b := constant before
  rw [← List.append_assoc] at a
  unfold value at a b
  rw [dot_append_one] at a
  have index : 1 + (base ++ before).length = j := by
    simp [before]; omega
  rw [index,Int.mul_one] at a
  omega

end NativeProof.MixedInteger
