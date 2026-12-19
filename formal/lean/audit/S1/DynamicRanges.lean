import DynamicLoans
import ProjectedRanges

/-! A checked window restricts the returned length, not the payload.
A singleton window and an element update affect the same array cell. -/
namespace Makoto.S1.Loans

variable {s out seed : Frame} {root i j l h k slot : Nat}
    {a b : Range} {xs ys zs : List Value} {x y : Value}

theorem Range.read_slice (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (live : allowedAll .read (a.slice xs) = true) :
    read s (a.loan root i) = some (.array (a.slice xs)) := by
  have size := Range.slice_length ha.ordered ha.valid
  unfold Range.slice at size live ⊢
  simp [read,readView,Range.loan,view,descend,source,ha.left,ha.right,window,
    guard,ha.ordered,ha.valid,Value.allowed,live,size]

theorem snapshot_range (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (live : allowedAll .read (a.slice xs) = true) :
    snapshot s seed [a.loan root i] = some (setSlot seed i (some (.array (a.slice xs)))) := by
  refine snapshot_one ?_ (Range.read_slice source ha live)
  simp [stable,Range.loan,ha.startFixed,ha.stopFixed]

theorem restore_range (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (returned : out i = some (.array ys)) :
    restore out [a.loan root i] s = some (setSlot s root (some (.array (a.put xs ys)))) := by
  change (out i).bind (fun z => (assign s ⟨root,[.range a.start a.stop]⟩ z).bind some) = _
  simp [returned,assign,view,source,descend,ha.left,ha.right,window,guard,
    ha.ordered,ha.valid,ha.size,Range.put]

theorem Range.inside (ha : a.Valid s root xs.length ys) (hit : a.contains k) :
    (a.put xs ys)[k]? = ys[k - a.lo]? := by
  have ord := ha.ordered
  have bound := ha.valid
  have len : (xs.take a.lo).length = a.lo := List.length_take_of_le (by omega)
  have both : (xs.take a.lo ++ ys).length = a.hi := by
    rw [List.length_append,len,ha.size]
    omega
  unfold Range.contains at hit
  unfold Range.put
  rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),len]

theorem Range.outside (ha : a.Valid s root xs.length ys) (miss : ¬a.contains k) :
    (a.put xs ys)[k]? = xs[k]? := by
  unfold Range.contains at miss
  exact (splice_frame ha.ordered ha.valid ha.size).2 k (by omega)

private theorem single_valid (source : s root = some (.array xs))
    (lo : index s l = some k) (hi : index s h = some (k+1)) (inside : k < xs.length) (v : Value) :
    (⟨l,h,k,k+1⟩ : Range).Valid s root xs.length [v] :=
  ⟨index_ne_array source lo,index_ne_array source hi,lo,hi,Nat.le_succ _,inside,by simp⟩

theorem Range.slice_one (atK : xs[k]? = some x) :
    (⟨l,h,k,k+1⟩ : Range).slice xs = [x] := by
  unfold Range.slice
  simp only [Nat.add_sub_cancel_left]
  apply List.ext_getElem?
  intro m
  cases m with
  | zero => simp [List.getElem?_drop,atK]
  | succ => simp [List.getElem?_take]

theorem snapshot_singleton (source : s root = some (.array xs))
    (lo : index s l = some k) (hi : index s h = some (k+1))
    (atK : xs[k]? = some x) (live : x.allowed .read = true) :
    snapshot s seed [(⟨l,h,k,k+1⟩ : Range).loan root i] =
      some (setSlot seed i (some (.array [x]))) := by
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp atK
  have ha := single_valid source lo hi hk x
  simpa only [Range.slice_one atK] using snapshot_range (i := i) (seed := seed)
    source ha (by simp [Range.slice_one atK,allowedAll,live])

theorem restore_singleton (source : s root = some (.array xs))
    (lo : index s l = some k) (hi : index s h = some (k+1))
    (inside : k < xs.length) (returned : out i = some (.array [y])) :
    restore out [(⟨l,h,k,k+1⟩ : Range).loan root i] s =
      some (setSlot s root (some (.array (xs.set k y)))) := by
  have ha := single_valid source lo hi inside y
  rw [restore_range source ha returned]
  congr 4
  apply List.ext_getElem?
  intro m
  by_cases eq : m = k
  · subst m
    rw [Range.inside ha (by simp [Range.contains]),List.getElem?_set_self inside]
    simp
  · rw [Range.outside ha (by simp [Range.contains]; omega),List.getElem?_set_ne (Ne.symm eq)]

theorem Range.put_first (ha : a.Valid s root xs.length (a.slice xs)) (active : a.lo < a.hi)
    (v : Value) : a.put xs ((a.slice xs).set 0 v) = xs.set a.lo v := by
  have here : a.Valid s root xs.length ((a.slice xs).set 0 v) :=
    { ha with size := by simp [ha.size] }
  apply List.ext_getElem?
  intro m
  have good := ha.valid
  by_cases eq : m = a.lo
  · subst m
    rw [Range.inside here (by simp [Range.contains,active]),Nat.sub_self,
      List.getElem?_set_self (by rw [ha.size]; omega),List.getElem?_set_self (by omega)]
  rw [List.getElem?_set_ne (Ne.symm eq)]
  by_cases hit : a.contains m
  · rw [Range.inside here hit]
    unfold Range.contains at hit
    unfold Range.slice
    rw [List.getElem?_set_ne (by omega),List.getElem?_take,if_pos (by omega),
      List.getElem?_drop,Nat.add_sub_of_le hit.1]
  exact Range.outside here hit

theorem restore_first (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length (a.slice xs)) (active : a.lo < a.hi)
    (returned : out i = some (.array ((a.slice xs).set 0 y))) :
    restore out [a.loan root i] s =
      some (setSlot s root (some (.array (xs.set a.lo y)))) := by
  have here : a.Valid s root xs.length ((a.slice xs).set 0 y) :=
    { ha with size := by simp [ha.size] }
  rw [restore_range source here returned,Range.put_first ha active]

end Makoto.S1.Loans
