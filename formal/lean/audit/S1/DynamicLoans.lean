import ProjectedFields

/-! Checked array projections. Dynamic disjointness compares the values
in the index slots, even when the slots have different names. Writing
through a loan keeps those slot values available to subsequent loans. -/
namespace Makoto.S1.Loans

def element (root formal slot : Nat) := projected root formal [.index slot]

variable {s seed out : Frame} {root i j slot other k n : Nat}
    {xs : List Value} {x y u v : Value}

theorem index_ne_array (source : s root = some (.array xs)) (idx : index s slot = some k) :
    slot ≠ root := by
  intro same
  subst slot
  simp [index,source] at idx

theorem index_preserved (fixed : slot ≠ root) (idx : index s slot = some k) (w : Value) :
    index (setSlot s root (some w)) slot = some k := by
  simpa [index,setSlot,fixed] using idx

theorem snapshot_one {g : Loan} (safe : stable [g] = true) (ok : read s g = some x) :
    snapshot s seed [g] = some (setSlot seed g.formal (some x)) := by
  unfold snapshot
  rw [if_pos (by simp [pairs,safe])]
  change (read s g).bind (fun y => some (setSlot seed g.formal (some y))) = _
  rw [ok]
  rfl

theorem read_element (source : s root = some (.array xs)) (idx : index s slot = some k)
    (atK : xs[k]? = some x) (live : x.allowed .read = true) :
    read s (element root i slot) = some x := by
  simp [read,readView,element,projected,view,source,descend,idx,atK,View.child,live,guard]

theorem snapshot_element (source : s root = some (.array xs)) (idx : index s slot = some k)
    (atK : xs[k]? = some x) (live : x.allowed .read = true) :
    snapshot s seed [element root i slot] = some (setSlot seed i (some x)) := by
  refine snapshot_one ?_ (read_element source idx atK live)
  simp [stable,element,projected,index_ne_array source idx]

theorem restore_element (source : s root = some (.array xs)) (idx : index s slot = some k)
    (inside : k < xs.length) (returned : out i = some y) :
    restore out [element root i slot] s = some (setSlot s root (some (.array (xs.set k y)))) := by
  change (out i).bind (fun z => (assign s ⟨root,[.index slot]⟩ z).bind some) = _
  simp [returned,assign,view,source,descend,idx,List.getElem?_eq_getElem inside,View.child]

theorem element_readback (source : s root = some (.array xs)) (idx : index s slot = some k)
    (inside : k < xs.length) (returned : out i = some y) (live : y.allowed .read = true) :
    ∃ t ws, restore out [element root i slot] s = some t ∧
      t root = some (.array ws) ∧ ws.length = xs.length ∧
      read t (element root i slot) = some y ∧
      (∀ m, m ≠ k → ws[m]? = xs[m]?) ∧ ∀ n, n ≠ root → t n = s n := by
  refine ⟨_,xs.set k y,restore_element source idx inside returned,if_pos rfl,by simp,?_,
    fun _ ne => List.getElem?_set_ne ne.symm,fun _ ne => slot_frame _ _ ne⟩
  exact read_element (if_pos rfl) (index_preserved (index_ne_array source idx) idx _)
    (List.getElem?_set_self inside) live

theorem elements_apart (a : index s slot = some k) (b : index s other = some n) :
    apart s (element root i slot) (element root j other) = true ↔ k ≠ n := by
  by_cases eq : slot = other
  · subst other
    have same := Option.some.inj (a.symm.trans b)
    simp [apart,element,projected,separate,same]
  · simp [apart,element,projected,separate,eq,a,b]

theorem snapshot_elements (source : s root = some (.array xs))
    (a : index s slot = some k) (b : index s other = some n)
    (atK : xs[k]? = some x) (atN : xs[n]? = some y)
    (liveK : x.allowed .read = true) (liveN : y.allowed .read = true)
    (formals : i ≠ j) (distinct : k ≠ n) :
    snapshot s seed [element root i slot,element root j other] =
      some (setSlot (setSlot seed j (some y)) i (some x)) := by
  refine snapshot_two formals ((elements_apart a b).mpr distinct) ?_
    (read_element source a atK liveK) (read_element source b atN liveN)
  simp [stable,element,projected,index_ne_array source a,index_ne_array source b]

theorem restore_elements (source : s root = some (.array xs))
    (a : index s slot = some k) (b : index s other = some n)
    (hk : k < xs.length) (hn : n < xs.length)
    (ok : apart s (element root i slot) (element root j other) = true)
    (left : out i = some u) (right : out j = some v) :
    let t := setSlot s root (some (.array ((xs.set k u).set n v)))
    restore out [element root i slot,element root j other] s = some t ∧
    restore out [element root j other,element root i slot] s = some t := by
  have h := (Focus.here s root).elements (index_ne_array source a) (index_ne_array source b)
    a b hk hn ((elements_apart a b).mp ok)
  exact h.restore_pair (a := xs[k]) (b := xs[n])
    (by simpa only [List.set_getElem_self] using source) left right

end Makoto.S1.Loans
