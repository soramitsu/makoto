import WindowFrame

/-! Restoring any number of independent loans uses the latest enclosing
array at every step. The result is specified cell by cell. A shared
formal contributes no write, even when returned absent or changed. -/
namespace Makoto.S1.Loans.Window

variable {s out : Frame} {root i k slot : Nat} {xs ys zs : List Value}
    {g : Loan} {gs : List Loan} {a : Range}

def Returned (s out : Frame) (g : Loan) : Prop :=
  g.exclusive = true → ∃ v, out g.formal = some v ∧ v.allowed .read = true ∧
    match g.place.path with
    | [.range l h] => ∃ ys lo hi, v = .array ys ∧ index s l = some lo ∧
        index s h = some hi ∧ ys.length = hi - lo
    | _ => True

def cell (s out : Frame) (g : Loan) (k : Nat) : Option Value :=
  match g.place.path with
  | [.index _] => out g.formal
  | [.range l _] => do
    let lo ← index s l
    let .array vs ← out g.formal | none
    vs[k - lo]?
  | _ => none

theorem returned_slice {asSlice : Bool} (left : index s a.start = some a.lo) (right : index s a.stop = some a.hi) :
    Returned s out (slice root i a true asSlice) ↔
      ∃ vs, out i = some (.array vs) ∧ allowedAll .read vs = true ∧ vs.length = a.hi - a.lo := by
  constructor
  · intro ret
    obtain ⟨v,saved,live,shape⟩ := ret rfl
    obtain ⟨vs,lo,hi,rfl,l,r,len⟩ := shape
    rw [left] at l
    rw [right] at r
    cases l
    cases r
    exact ⟨vs,saved,live,len⟩
  · rintro ⟨vs,saved,live,len⟩ _
    exact ⟨_,saved,live,vs,a.lo,a.hi,rfl,left,right,len⟩

theorem restore_slice {asSlice : Bool} (source : s root = some (.array xs))
    (valid : a.Valid s root xs.length ys) (returned : out i = some (.array ys)) :
    restore out [slice root i a true asSlice] s =
      some (setSlot s root (some (.array (a.put xs ys)))) := by
  cases asSlice with
  | false => exact restore_range source valid returned
  | true =>
    have size := Range.slice_length valid.ordered valid.valid
    unfold Range.slice at size
    have done : write s (slice root i a true) (.array ys) =
        some (setSlot s root (some (.array (a.put xs ys)))) := by
      change (do
        let v ← view s ⟨root,[.range a.start a.stop]⟩
        let vs ← v.value.elems
        guard (vs.length == ys.length)
        match v.value with
        | .array _ => some (Value.array ys)
        | .vector _ cap => some (.vector ys cap)
        | _ => none).bind (assign s ⟨root,[.range a.start a.stop]⟩) = _
      simp [assign,view,source,descend,valid.left,valid.right,window,guard,valid.ordered,
        valid.valid,Value.elems,size,valid.size,Range.put]
    change (out i).bind (fun z => (write s (slice root i a true) z).bind some) = _
    rw [returned]
    exact congrArg (fun x => x.bind some) done

private def update (s : Frame) (root : Nat) (xs : List Value) :=
  setSlot s root (some (.array xs))

private theorem shadow : update (update s root xs) root ys = update s root ys := by
  funext j
  by_cases eq : j = root <;> simp [update,setSlot,eq]

private theorem put (source : s root = some (.array zs))
    (valid : Valid s root xs.length g) (ret : Returned s out g) :
    ∃ ys : List Value,
      restore out [g] (update s root xs) = some (update s root ys) ∧
      ys.length = xs.length ∧
      (g.exclusive = true → ∀ k, covers s g k → ys[k]? = cell s out g k) ∧
      ∀ k, (g.exclusive = true → ¬covers s g k) → ys[k]? = xs[k]? := by
  cases ex : g.exclusive with
  | false =>
    exact ⟨xs,by simp [restore,ex],rfl,by simp,fun _ _ => rfl⟩
  | true =>
    cases valid with
    | @elem i e slot k idx bound =>
      change e = true at ex
      subst e
      obtain ⟨v,saved,_,_⟩ := ret rfl
      have now : index (update s root xs) slot = some k :=
        index_preserved (index_ne_array source idx) idx _
      have done : restore out [atIndex root i slot true] (update s root xs) =
          some (update (update s root xs) root (xs.set k v)) :=
        restore_element (if_pos rfl) now bound saved
      rw [shadow] at done
      refine ⟨xs.set k v,done,by simp,?_,?_⟩
      · intro _ m hit
        change index s slot = some m at hit
        rw [idx] at hit
        cases hit
        exact (List.getElem?_set_self bound).trans saved.symm
      · intro m off
        apply List.getElem?_set_ne
        intro eq
        subst m
        exact off rfl idx
    | @range i e a asSlice left right ord bound =>
      change e = true at ex
      subst e
      obtain ⟨vs,saved,_,len⟩ := (returned_slice left right).mp ret
      have fixed := index_ne_array source left
      have fixed' := index_ne_array source right
      have now : a.Valid (update s root xs) root xs.length vs :=
        ⟨fixed,fixed',index_preserved fixed left _,index_preserved fixed' right _,ord,bound,len⟩
      have done : restore out [slice root i a true asSlice] (update s root xs) =
          some (update (update s root xs) root (a.put xs vs)) :=
        restore_slice (if_pos rfl) now saved
      rw [shadow] at done
      refine ⟨a.put xs vs,done,(splice_frame ord bound len).1,?_,?_⟩
      · intro _ m hit
        have inside : a.contains m := by simpa [covers,slice,left,right,Range.contains] using hit
        rw [Range.inside now inside]
        simp [cell,slice,left,saved]
      · intro m off
        apply Range.outside now
        simpa [covers,slice,left,right,Range.contains] using off rfl


/-- The caller's array after all writebacks. Every returned cell has
its callee value. Only cells of exclusive projections may change. -/
structure Contents (s out : Frame) (gs : List Loan) (xs ys : List Value) : Prop where
  same : ys.length = xs.length
  written : ∀ g ∈ gs, g.exclusive = true → ∀ k, covers s g k → ys[k]? = cell s out g k
  untouched : ∀ k, (∀ g ∈ gs, g.exclusive = true → ¬covers s g k) → ys[k]? = xs[k]?

private theorem restore_aux (source : s root = some (.array zs))
    (valid : ∀ g ∈ gs, Valid s root xs.length g) (ok : gs.Pairwise (Independent s))
    (returned : ∀ g ∈ gs, Returned s out g) :
    ∃ ys, restore out gs (update s root xs) = some (update s root ys) ∧
      Contents s out gs xs ys := by
  induction gs generalizing xs with
  | nil => exact ⟨xs,rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨off,rest⟩ := List.pairwise_cons.mp ok
    obtain ⟨ws,first,same,inside,outside⟩ := put source (valid g List.mem_cons_self)
      (returned g List.mem_cons_self)
    have later (h : Loan) (mem : h ∈ gs) : Valid s root ws.length h := by
      rw [same]
      exact valid h (List.mem_cons_of_mem _ mem)
    obtain ⟨ys,last,ct⟩ := ih later rest (fun h mem => returned h (List.mem_cons_of_mem _ mem))
    refine ⟨ys,(restore_append gs first).trans last,ct.same.trans same,?_,?_⟩
    · intro h mem ex k hit
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (ct.untouched k (fun f seen _ => (off f seen (Or.inl ex)).2 k hit)).trans
          (inside ex k hit)
      exact ct.written h mem ex k hit
    · intro k safe
      exact (ct.untouched k (fun h mem => safe h (List.mem_cons_of_mem _ mem))).trans
        (outside k (safe g List.mem_cons_self))

theorem restore_contents (source : s root = some (.array xs))
    (valid : ∀ g ∈ gs, Valid s root xs.length g) (ok : pairs s gs = true)
    (returned : ∀ g ∈ gs, Returned s out g) :
    ∃ ys, restore out gs s = some (setSlot s root (some (.array ys))) ∧
      Contents s out gs xs ys := by
  have initial : update s root xs = s := by
    funext j
    by_cases eq : j = root <;> simp [update,setSlot,eq,source]
  obtain ⟨ys,done,ct⟩ := restore_aux source valid ((pairs_iff valid).mp ok) returned
  rw [initial] at done
  exact ⟨ys,done,ct⟩

theorem Contents.unique {hs : List Loan} (one : Contents s out gs xs ys)
    (two : Contents s out hs xs zs) (same : ∀ g, g ∈ gs ↔ g ∈ hs) : ys = zs := by
  apply List.ext_getElem?
  intro k
  by_cases free : ∀ g ∈ gs, g.exclusive = true → ¬covers s g k
  · exact (one.untouched k free).trans (two.untouched k
      (fun g mem => free g ((same g).mpr mem))).symm
  simp only [Classical.not_forall,Classical.not_not] at free
  obtain ⟨g,mem,ex,hit⟩ := free
  exact (one.written g mem ex k hit).trans (two.written g ((same g).mp mem) ex k hit).symm

theorem restore_perm {hs : List Loan} (source : s root = some (.array xs))
    (valid : ∀ g ∈ gs, Valid s root xs.length g) (ok : pairs s gs = true)
    (returned : ∀ g ∈ gs, Returned s out g) (perm : gs.Perm hs) :
    restore out gs s = restore out hs s := by
  have valid' := fun h (mem : h ∈ hs) => valid h (perm.mem_iff.mpr mem)
  have ok' := (pairs_iff valid').mpr (perm.pairwise ((pairs_iff valid).mp ok) Independent.symm)
  obtain ⟨ys,left,one⟩ := restore_contents source valid ok returned
  obtain ⟨zs,right,two⟩ := restore_contents source valid' ok'
    (fun h mem => returned h (perm.mem_iff.mpr mem))
  rw [left,right,one.unique two (fun _ => perm.mem_iff)]


theorem Contents.shared (ct : Contents s out gs xs ys) (ok : gs.Pairwise (Independent s))
    (mem : g ∈ gs) (shared : g.exclusive = false) (hit : covers s g k) : ys[k]? = xs[k]? := by
  have all : gs.Pairwise (fun a b => a = b ∨ Independent s a b) :=
    ok.imp fun h => Or.inr h
  have both := List.Pairwise.forall_of_forall_of_flip (R := fun a b => a = b ∨ Independent s a b)
    (fun _ _ => Or.inl rfl) all (ok.imp (fun h => Or.inr h.symm))
  apply ct.untouched
  intro h seen ex
  rcases both mem seen with rfl | sep
  · simp [shared] at ex
  exact (sep (Or.inr ex)).2 k hit

private theorem slice_untouched (ord : a.lo ≤ a.hi) (bound : a.hi ≤ xs.length)
    (same : ∀ k, a.contains k → ys[k]? = xs[k]?) : a.slice ys = a.slice xs := by
  apply Range.slice_eq ord (Range.slice_length ord bound)
  intro k hit
  rw [same k hit]
  unfold Range.contains at hit
  unfold Range.slice
  rw [List.getElem?_take,if_pos (by omega),List.getElem?_drop,Nat.add_sub_of_le hit.1]

theorem Contents.readback (ct : Contents s out gs xs ys) (source : s root = some (.array xs))
    (ok : gs.Pairwise (Independent s)) (mem : g ∈ gs) (valid : Valid s root xs.length g)
    (ret : Returned s out g) :
    read (setSlot s root (some (.array ys))) g =
      if g.exclusive then out g.formal else read s g := by
  have current : setSlot s root (some (.array ys)) root = some (.array ys) := if_pos rfl
  cases valid with
  | @elem i ex slot k idx bound =>
    have now := index_preserved (index_ne_array source idx) idx (.array ys)
    cases ex with
    | true =>
      obtain ⟨v,saved,live,_⟩ := ret rfl
      have hit : ys[k]? = some v := (ct.written _ mem rfl k idx).trans saved
      rw [read_atIndex current now hit,if_pos live,saved]
      rfl
    | false =>
      have hit := (ct.shared ok mem rfl (k := k) idx).trans (List.getElem?_eq_getElem bound)
      rw [if_neg (by simp [atIndex]),read_atIndex current now hit,
        read_atIndex source idx (List.getElem?_eq_getElem bound)]
  | @range i ex a asSlice left right ord bound =>
    have low := index_preserved (index_ne_array source left) left (.array ys)
    have high := index_preserved (index_ne_array source right) right (.array ys)
    have now : a.hi ≤ ys.length := by rw [ct.same]; exact bound
    rw [read_slice current low high ord now]
    cases ex with
    | true =>
      obtain ⟨vs,saved,live,len⟩ := (returned_slice left right).mp ret
      have eq : a.slice ys = vs := by
        apply Range.slice_eq ord len
        intro m hit
        have inside : covers s (slice root i a true asSlice) m := by
          simpa [covers,slice,left,right,Range.contains] using hit
        rw [ct.written _ mem rfl m inside]
        simp [cell,slice,left,saved]
      simp [eq,live,slice,saved]
    | false =>
      have same : a.slice ys = a.slice xs := by
        apply slice_untouched ord bound
        intro m hit
        apply ct.shared ok mem rfl
        simpa [covers,slice,left,right,Range.contains] using hit
      rw [same,if_neg (show (slice root i a false asSlice).exclusive ≠ true by simp [slice]),
        read_slice source left right ord bound]

theorem restore_all (source : s root = some (.array xs))
    (valid : ∀ g ∈ gs, Valid s root xs.length g) (ok : pairs s gs = true)
    (returned : ∀ g ∈ gs, Returned s out g) :
    ∃ ys, restore out gs s = some (setSlot s root (some (.array ys))) ∧
      ys.length = xs.length ∧
      (∀ g ∈ gs, read (setSlot s root (some (.array ys))) g =
        if g.exclusive then out g.formal else read s g) ∧
      (∀ k, (∀ g ∈ gs, g.exclusive = true → ¬covers s g k) → ys[k]? = xs[k]?) ∧
      ∀ j, j ≠ root → setSlot s root (some (.array ys)) j = s j := by
  obtain ⟨ys,done,ct⟩ := restore_contents source valid ok returned
  exact ⟨ys,done,ct.same,fun g mem => ct.readback source ((pairs_iff valid).mp ok)
    mem (valid g mem) (returned g mem),ct.untouched,fun _ ne => slot_frame _ _ ne⟩

end Makoto.S1.Loans.Window
