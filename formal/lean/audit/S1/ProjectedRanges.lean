import ProjectedFields

/-! Bounds, disjointness and window restoration for checked slices. -/
namespace Makoto.S1.Loans

variable {s out seed : Frame} {a b : Range} {xs ys zs : List Value} {root i j k : Nat}

def Range.slice (a : Range) (xs : List Value) : List Value :=
  (xs.drop a.lo).take (a.hi - a.lo)

theorem Range.slice_length (ord : a.lo ≤ a.hi) (bound : a.hi ≤ xs.length) :
    (a.slice xs).length = a.hi - a.lo := by
  unfold Range.slice
  exact List.length_take_of_le (by rw [List.length_drop]; omega)

theorem Range.apart_iff (la : index s a.start = some a.lo) (ra : index s a.stop = some a.hi)
    (lb : index s b.start = some b.lo) (rb : index s b.stop = some b.hi) :
    apart s (a.loan root i) (b.loan root j) = true ↔
      (a.start ≠ b.start ∨ a.stop ≠ b.stop) ∧ a.Disjoint b := by
  simp [apart, Range.loan, separate, la, ra, lb, rb, Range.Disjoint]
  grind

theorem allowed_all_iff {m : Access} : allowedAll m xs = true ↔ ∀ x ∈ xs, x.allowed m = true := by
  induction xs with
  | nil => simp [allowedAll]
  | cons _ _ ih => simp [allowedAll,ih]

theorem read_range (source : s root = some (.array xs))
    (left : index s a.start = some a.lo) (right : index s a.stop = some a.hi)
    (ord : a.lo ≤ a.hi) (bound : a.hi ≤ xs.length) (live : ∀ x ∈ xs, x.allowed .read = true) :
    read s (a.loan root i) = some (.array (a.slice xs)) := by
  have valid : allowedAll .read (a.slice xs) = true := by
    apply allowed_all_iff.mpr
    intro x seen
    exact live x (List.mem_of_mem_drop (List.mem_of_mem_take seen))
  have len := Range.slice_length ord bound
  unfold Range.slice at valid len ⊢
  simp [read,readView,Range.loan,view,descend,source,left,right,window,
    guard,ord,bound,Value.allowed,valid,len]

theorem snapshot_ranges (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (hb : b.Valid s root xs.length zs)
    (ok : apart s (a.loan root i) (b.loan root j) = true) (ne : i ≠ j)
    (live : ∀ x ∈ xs, x.allowed .read = true) :
    snapshot s seed [a.loan root i,b.loan root j] =
      some (setSlot (setSlot seed j (some (.array (b.slice xs)))) i (some (.array (a.slice xs)))) := by
  refine snapshot_two ne ok ?_
    (read_range source ha.left ha.right ha.ordered ha.valid live)
    (read_range source hb.left hb.right hb.ordered hb.valid live)
  simp [stable,Range.loan,ha.startFixed,ha.stopFixed,hb.startFixed,hb.stopFixed]

-- A store at offset zero inside each slice becomes a store at each
-- checked lower endpoint in the caller, independently of loan order.
private theorem first_offset {v : Value} (hit : a.contains k) :
    ((a.slice xs).set 0 v)[k - a.lo]? = (xs.set a.lo v)[k]? := by
  unfold Range.contains at hit
  unfold Range.slice
  by_cases atStart : k = a.lo
  · subst k
    simp [List.getElem?_set]
    split <;> split <;> first | rfl | omega
  · rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
      List.getElem?_take,if_pos (by omega),List.getElem?_drop,Nat.add_sub_of_le hit.1]

theorem restore_firsts {x y : Value} (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length (a.slice xs)) (hb : b.Valid s root xs.length (b.slice xs))
    (nonempty : a.lo < a.hi ∧ b.lo < b.hi)
    (ok : apart s (a.loan root i) (b.loan root j) = true)
    (ya : out i = some (.array ((a.slice xs).set 0 x)))
    (yb : out j = some (.array ((b.slice xs).set 0 y))) :
    let t := setSlot s root (some (.array ((xs.set a.lo x).set b.lo y)))
    restore out [a.loan root i,b.loan root j] s = some t ∧
    restore out [b.loan root j,a.loan root i] s = some t := by
  have ha' : a.Valid s root xs.length ((a.slice xs).set 0 x) :=
    { ha with size := by simp [ha.size] }
  have hb' : b.Valid s root xs.length ((b.slice xs).set 0 y) :=
    { hb with size := by simp [hb.size] }
  obtain ⟨ws,left,right,_,first,last,other⟩ := two_ranges source ha' hb' ok ya yb
  have sep := disjoint ha hb ok
  unfold Range.Disjoint at sep
  have eq : ws = (xs.set a.lo x).set b.lo y := by
    apply List.ext_getElem?
    intro k
    by_cases h : a.contains k
    · rw [first k h,first_offset h,List.getElem?_set_ne (i := b.lo) (by unfold Range.contains at h; omega)]
    by_cases g : b.contains k
    · rw [last k g,first_offset g,List.getElem?_set,List.getElem?_set,List.length_set]
      rw [List.getElem?_set_ne (by unfold Range.contains at g; omega)]
    rw [other k h g]
    unfold Range.contains at h g
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
  rw [eq] at left right
  exact ⟨left,right⟩

end Makoto.S1.Loans
