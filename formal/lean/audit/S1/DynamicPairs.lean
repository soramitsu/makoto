import DynamicRanges

/-! Restoring a slice permits any payload of the checked length.
Readback through the same slots recovers the entire returned payload,
and disjoint element and slice writebacks commute. -/
namespace Makoto.S1.Loans

variable {s out seed t : Frame} {root i j slot k : Nat}
    {a b : Range} {xs ys zs ws : List Value} {x y : Value}

theorem Range.slice_eq (ord : a.lo ≤ a.hi) (size : ys.length = a.hi - a.lo)
    (contents : ∀ n, a.contains n → ws[n]? = ys[n - a.lo]?) :
    a.slice ws = ys := by
  apply List.ext_getElem?
  intro n
  unfold Range.slice
  rw [List.getElem?_take]
  split
  · rw [List.getElem?_drop,contents _ (by unfold Range.contains; omega),Nat.add_sub_cancel_left]
  · exact (List.getElem?_eq_none_iff.mpr (by omega)).symm

private theorem after (valid : a.Valid s root xs.length ys) (same : ws.length = xs.length) :
    a.Valid (setSlot s root (some (.array ws))) root ws.length ys :=
  ⟨valid.startFixed,valid.stopFixed,index_preserved valid.startFixed valid.left _,
    index_preserved valid.stopFixed valid.right _,valid.ordered,
    same.symm ▸ valid.valid,valid.size⟩

private theorem read_updated (valid : a.Valid s root xs.length ys)
    (same : ws.length = xs.length)
    (cells : ∀ n, a.contains n → ws[n]? = ys[n - a.lo]?)
    (live : allowedAll .read ys = true) :
    read (setSlot s root (some (.array ws))) (a.loan root i) = some (.array ys) := by
  have eq := Range.slice_eq valid.ordered valid.size cells
  have now := after valid same
  simpa only [eq] using Range.read_slice (i := i) (xs := ws)
    (if_pos rfl) now (eq.symm ▸ live)

theorem range_readback (source : s root = some (.array xs))
    (valid : a.Valid s root xs.length ys) (returned : out i = some (.array ys))
    (live : allowedAll .read ys = true) :
    ∃ t ws, restore out [a.loan root i] s = some t ∧
      t root = some (.array ws) ∧ ws.length = xs.length ∧ read t (a.loan root i) = some (.array ys) ∧
      (∀ n, ¬a.contains n → ws[n]? = xs[n]?) ∧ ∀ m, m ≠ root → t m = s m := by
  have same : (a.put xs ys).length = xs.length :=
    (splice_frame valid.ordered valid.valid valid.size).1
  exact ⟨_,a.put xs ys,restore_range source valid returned,if_pos rfl,same,
    read_updated valid same (fun _ => Range.inside valid) live,
    fun _ => Range.outside valid,fun _ ne => slot_frame _ _ ne⟩

theorem ranges_readback (source : s root = some (.array xs))
    (ha : a.Valid s root xs.length ys) (hb : b.Valid s root xs.length zs)
    (ok : apart s (a.loan root i) (b.loan root j) = true)
    (ya : out i = some (.array ys)) (yb : out j = some (.array zs))
    (liveA : allowedAll .read ys = true) (liveB : allowedAll .read zs = true) :
    ∃ t ws, restore out [a.loan root i,b.loan root j] s = some t ∧
      restore out [b.loan root j,a.loan root i] s = some t ∧
      t root = some (.array ws) ∧ ws.length = xs.length ∧
      read t (a.loan root i) = some (.array ys) ∧ read t (b.loan root j) = some (.array zs) ∧
      (∀ n, ¬a.contains n → ¬b.contains n → ws[n]? = xs[n]?) ∧
      ∀ m, m ≠ root → t m = s m := by
  obtain ⟨ws,lr,rl,same,left,right,untouched⟩ := two_ranges source ha hb ok ya yb
  exact ⟨_,ws,lr,rl,if_pos rfl,same,read_updated ha same left liveA,
    read_updated hb same right liveB,untouched,fun _ ne => slot_frame _ _ ne⟩

theorem element_range_apart (left : index s a.start = some a.lo)
    (right : index s a.stop = some a.hi) (idx : index s slot = some k) :
    apart s (element root i slot) (a.loan root j) = true ↔ ¬a.contains k := by
  simp only [apart,element,projected,Range.loan,separate,bne_self_eq_false,
    Bool.not_true,Bool.false_and,Bool.false_or]
  change (match index s slot,index s a.start,index s a.stop with
    | some n,some lo,some hi => n < lo || hi ≤ n
    | _,_,_ => false) = true ↔ _
  simp [idx,left,right,Range.contains]
  omega

theorem snapshot_mixed (source : s root = some (.array xs))
    (idx : index s slot = some k) (atK : xs[k]? = some x)
    (ha : a.Valid s root xs.length ys) (live : x.allowed .read = true)
    (ready : allowedAll .read (a.slice xs) = true) (ne : i ≠ j) (outside : ¬a.contains k) :
    snapshot s seed [element root i slot,a.loan root j] =
      some (setSlot (setSlot seed j (some (.array (a.slice xs)))) i (some x)) := by
  refine snapshot_two ne ((element_range_apart ha.left ha.right idx).mpr outside) ?_
    (read_element source idx atK live) (Range.read_slice source ha ready)
  simp [stable,element,projected,Range.loan,index_ne_array source idx,ha.startFixed,ha.stopFixed]

theorem restore_append {ls : List Loan} (rest : List Loan) (ok : restore out ls s = some t) :
    restore out (ls ++ rest) s = restore out rest t := by
  induction ls generalizing s with
  | nil => cases ok; rfl
  | cons g gs ih =>
    cases ex : g.exclusive with
    | false => simpa [restore,ex] using ih (s := s) (by simpa [restore,ex] using ok)
    | true =>
      simp only [restore,ex,if_true] at ok
      obtain ⟨z,returned,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨u,written,ok⟩ := Option.bind_eq_some_iff.mp ok
      simp [restore,ex,returned,written,ih ok]

theorem Range.put_set (valid : a.Valid s root xs.length ys) (off : ¬a.contains k) (v : Value) :
    a.put (xs.set k v) ys = (a.put xs ys).set k v := by
  have later := after valid (show (xs.set k v).length = xs.length by simp)
  have same : (a.put xs ys).length = xs.length :=
    (splice_frame valid.ordered valid.valid valid.size).1
  apply List.ext_getElem?
  intro n
  by_cases eq : n = k
  · subst n
    rw [Range.outside later off,List.getElem?_set,List.getElem?_set,same,if_pos rfl,if_pos rfl]
  rw [List.getElem?_set_ne (Ne.symm eq)]
  by_cases hit : a.contains n
  · rw [Range.inside later hit,Range.inside valid hit]
  · rw [Range.outside later hit,Range.outside valid hit,List.getElem?_set_ne (Ne.symm eq)]

theorem restore_mixed (source : s root = some (.array xs)) (idx : index s slot = some k)
    (inside : k < xs.length) (ha : a.Valid s root xs.length ys)
    (ok : apart s (element root i slot) (a.loan root j) = true)
    (left : out i = some y) (right : out j = some (.array ys)) :
    let result := setSlot s root (some (.array ((a.put xs ys).set k y)))
    restore out [element root i slot,a.loan root j] s = some result ∧
    restore out [a.loan root j,element root i slot] s = some result := by
  have off := (element_range_apart ha.left ha.right idx).mp ok
  have same : (a.put xs ys).length = xs.length :=
    (splice_frame ha.ordered ha.valid ha.size).1
  have ha' := after ha (show (xs.set k y).length = xs.length by simp)
  have la := restore_append [a.loan root j] (restore_element source idx inside left)
  have al := restore_append [element root i slot] (restore_range source ha right)
  rw [restore_range (if_pos rfl) ha' right,Range.put_set ha off] at la
  have later := index_preserved (index_ne_array source idx) idx (.array (a.put xs ys))
  rw [restore_element (xs := a.put xs ys) (if_pos rfl) later (by omega) left] at al
  have twice (v w : Value) :
      setSlot (setSlot s root (some v)) root (some w) = setSlot s root (some w) := by
    funext m
    by_cases h : m = root <;> simp [setSlot,h]
  rw [twice] at la al
  exact ⟨la,al⟩

-- The range ends exactly at the destination supplied through slot 3.
-- Slot 5 has a different name but points to the same destination.
namespace DynamicControls

private def byte (v : Int) := Value.num .u8 v
private def before : Frame
  | 0 => some (.array [byte 0,byte 1,byte 2,byte 3])
  | 1 => some (.num .usize 1)
  | 2 | 3 | 5 => some (.num .usize 3)
  | 4 => some (.num .usize 2)
  | 6 => some (.num .usize 4)
  | _ => none

private def empty : Frame := fun _ => none
private def slice := (⟨1,2,1,3⟩ : Range).loan 0 1

theorem separation :
    (snapshot before empty [element 0 0 3,slice]).isSome = true ∧
    snapshot before empty [element 0 0 4,slice] = none ∧
    snapshot before empty [element 0 0 1,slice] = none ∧
    snapshot before empty [element 0 0 3,element 0 1 5] = none ∧
    snapshot before empty [element 0 0 6] = none ∧
    snapshot before empty [element 0 0 7] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def returning (ys : List Value) : Frame
  | 0 => some (byte 6)
  | 1 => some (.array ys)
  | _ => none

theorem replacement :
    let update := returning [byte 8,byte 4]
    let changed := some (Value.array [byte 0,byte 8,byte 4,byte 6])
    (restore update [element 0 0 3,slice] before).bind (fun s => s 0) = changed ∧
    (restore update [slice,element 0 0 3] before).bind (fun s => s 0) = changed ∧
    restore (returning [byte 8]) [element 0 0 3,slice] before = none ∧
    restore (returning [byte 8,byte 4,byte 6]) [slice,element 0 0 3] before = none ∧
    restore empty [slice] before = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end DynamicControls

end Makoto.S1.Loans
