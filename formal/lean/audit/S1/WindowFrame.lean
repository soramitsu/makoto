import WindowLoans

/-! Index and terminal range loans of one array. The projection checker
compares run-time offsets and also rejects identical exclusive paths,
including two spellings of the same empty projection using identical slots.
Two shared loans may coincide. -/
namespace Makoto.S1.Loans.Window

variable {s seed out t : Frame} {root i j k n slot : Nat} {xs ys : List Value}
    {g h : Loan} {gs : List Loan} {a b : Range}

def atIndex (root formal slot : Nat) (ex : Bool) : Loan :=
  ⟨formal,⟨root,[.index slot]⟩,ex,false⟩

def slice (root formal : Nat) (a : Range) (ex : Bool) (asSlice : Bool := true) : Loan :=
  ⟨formal,⟨root,[.range a.start a.stop]⟩,ex,asSlice⟩

inductive Valid (s : Frame) (root n : Nat) : Loan → Prop
  | elem (i : Nat) (ex : Bool) {slot k : Nat} (idx : index s slot = some k) (bound : k < n) :
      Valid s root n (atIndex root i slot ex)
  | range (i : Nat) (ex : Bool) (a : Range) {asSlice : Bool}
      (left : index s a.start = some a.lo) (right : index s a.stop = some a.hi)
      (ordered : a.lo ≤ a.hi) (bound : a.hi ≤ n) : Valid s root n (slice root i a ex asSlice)

def covers (s : Frame) (g : Loan) (k : Nat) : Prop :=
  match g.place.path with
  | [.index slot] => index s slot = some k
  | [.range l h] =>
      match index s l, index s h with
      | some lo, some hi => lo ≤ k ∧ k < hi
      | _,_ => False
  | _ => False

def Independent (s : Frame) (g h : Loan) : Prop :=
  g.exclusive = true ∨ h.exclusive = true →
    g.place.path ≠ h.place.path ∧ ∀ k, covers s g k → ¬covers s h k

theorem Independent.symm (ok : Independent s g h) : Independent s h g := by
  intro ex
  obtain ⟨ne,off⟩ := ok ex.symm
  exact ⟨ne.symm,fun k left right => off k right left⟩

private theorem separate_mixed (left : index s a.start = some a.lo)
    (right : index s a.stop = some a.hi) (idx : index s slot = some k) :
    separate s [.index slot] [.range a.start a.stop] = true ↔ ¬a.contains k := by
  simpa [apart,element,projected,Range.loan] using
    (element_range_apart (root := 0) (i := 0) (j := 0) left right idx)

private theorem separate_reverse (left : index s a.start = some a.lo)
    (right : index s a.stop = some a.hi) (idx : index s slot = some k) :
    separate s [.range a.start a.stop] [.index slot] = true ↔ ¬a.contains k :=
  separate_mixed left right idx

private theorem separate_ranges (la : index s a.start = some a.lo)
    (ra : index s a.stop = some a.hi) (lb : index s b.start = some b.lo)
    (rb : index s b.stop = some b.hi) (oa : a.lo ≤ a.hi) (ob : b.lo ≤ b.hi) :
    separate s [.range a.start a.stop] [.range b.start b.stop] = true ↔
      (a.start ≠ b.start ∨ a.stop ≠ b.stop) ∧ ∀ k, a.contains k → ¬b.contains k := by
  have eq : a.Disjoint b ↔ ∀ k, a.contains k → ¬b.contains k := by
    unfold Range.Disjoint Range.contains
    constructor
    · intro dis k
      omega
    · intro dis
      have l := dis a.lo
      have r := dis b.lo
      omega
  simpa [apart,Range.loan,eq] using
    (Range.apart_iff (root := 0) (i := 0) (j := 0) la ra lb rb)

theorem apart_iff (va : Valid s root n g) (vb : Valid s root n h) :
    apart s g h = true ↔ Independent s g h := by
  cases va with
  | @elem i ex slot k idx hk =>
    cases vb with
    | @elem j ey other m pos hm =>
      by_cases same : slot = other
      · subst other
        simp [apart,Independent,atIndex,separate] <;> grind
      · simp [apart,Independent,atIndex,separate,same,covers,idx,pos] <;> grind
    | range j ey b lb rb ob hb =>
      simp [apart,Independent,atIndex,slice,covers,separate_mixed lb rb idx,idx,lb,rb,
        Range.contains] <;> grind
  | range i ex a la ra oa ha =>
    cases vb with
    | @elem j ey other m pos hm =>
      simp [apart,Independent,atIndex,slice,covers,separate_reverse la ra pos,pos,la,ra,
        Range.contains] <;> grind
    | range j ey b lb rb ob hb =>
      simp [apart,Independent,slice,covers,separate_ranges la ra lb rb oa ob,la,ra,lb,rb,
        Range.contains] <;> grind

theorem pairs_iff (valid : ∀ g ∈ gs, Valid s root n g) :
    pairs s gs = true ↔ gs.Pairwise (Independent s) := by
  induction gs with
  | nil => simp [pairs]
  | cons g gs ih =>
    have rest := fun h (mem : h ∈ gs) => valid h (List.mem_cons_of_mem _ mem)
    rw [pairs,Bool.and_eq_true,List.all_eq_true,List.pairwise_cons,ih rest]
    exact and_congr_left' (forall_congr' fun h => forall_congr' fun mem =>
      apart_iff (valid g List.mem_cons_self) (rest h mem))


theorem Valid.root_eq (valid : Valid s root n g) : g.place.root = root := by
  cases valid <;> rfl

theorem indices_stable (source : s root = some (.array xs))
    (valid : ∀ g ∈ gs, Valid s root xs.length g) : stable gs = true := by
  have fixed (j m : Nat) (checked : index s j = some m) :
      (gs.all fun h => !h.exclusive || j != h.place.root) = true := by
    apply List.all_eq_true.mpr
    intro h mem
    simp [(valid h mem).root_eq,index_ne_array source checked]
  apply List.all_eq_true.mpr
  intro g mem
  cases valid g mem with
  | elem i ex idx bound => simp [atIndex,fixed _ _ idx]
  | range i ex a left right ord bound => simp [slice,fixed _ _ left,fixed _ _ right]

theorem read_atIndex {ex : Bool} {v : Value} (source : s root = some (.array xs))
    (idx : index s slot = some k) (atK : xs[k]? = some v) :
    read s (atIndex root i slot ex) = if v.allowed .read then some v else none := by
  cases live : v.allowed .read <;>
    simp [read,readView,atIndex,view,source,descend,idx,atK,View.child,live,guard]

theorem read_slice {ex asSlice : Bool} (source : s root = some (.array xs))
    (left : index s a.start = some a.lo) (right : index s a.stop = some a.hi)
    (ord : a.lo ≤ a.hi) (bound : a.hi ≤ xs.length) :
    read s (slice root i a ex asSlice) =
      if allowedAll .read (a.slice xs) then some (.array (a.slice xs)) else none := by
  have size := Range.slice_length ord bound
  unfold Range.slice at size ⊢
  cases asSlice <;> cases live : allowedAll .read ((xs.drop a.lo).take (a.hi - a.lo)) <;>
    simp [read,readView,slice,view,descend,source,left,right,window,guard,ord,bound,
      Value.allowed,Value.elems,live,size]

theorem Valid.ready (valid : Valid s root xs.length g) (source : s root = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) : ∃ v, read s g = some v := by
  cases valid with
  | @elem i ex slot k idx bound =>
    rw [read_atIndex source idx (List.getElem?_eq_getElem bound),
      if_pos (live _ (List.getElem_mem _))]
    exact ⟨_,rfl⟩
  | range i ex a left right ord bound =>
    have ready : allowedAll .read (a.slice xs) = true :=
      allowed_all_iff.mpr fun _ mem => live _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))
    rw [read_slice source left right ord bound,if_pos ready]
    exact ⟨_,rfl⟩

theorem snapshot_all (source : s root = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) (valid : ∀ g ∈ gs, Valid s root xs.length g)
    (distinct : (gs.map Loan.formal).Nodup) (ok : pairs s gs = true) :
    ∃ t, snapshot s seed gs = some t ∧
      (∀ g ∈ gs, ∃ v, read s g = some v ∧ t g.formal = some v) ∧
      ∀ i, i ∉ gs.map Loan.formal → t i = seed i :=
  snapshot_bindings distinct ok (indices_stable source valid)
    fun g mem => (valid g mem).ready source live

theorem snapshot_perm {hs : List Loan} (source : s root = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) (valid : ∀ g ∈ gs, Valid s root xs.length g)
    (distinct : (gs.map Loan.formal).Nodup) (ok : pairs s gs = true) (perm : gs.Perm hs) :
    snapshot s seed gs = snapshot s seed hs := by
  have valid' := fun h (mem : h ∈ hs) => valid h (perm.mem_iff.mpr mem)
  have ok' := (pairs_iff valid').mpr (perm.pairwise ((pairs_iff valid).mp ok) Independent.symm)
  have formals := perm.map Loan.formal
  obtain ⟨t,left,bound,fixed⟩ := snapshot_all (seed := seed) source live valid distinct ok
  obtain ⟨u,right,bound',fixed'⟩ := snapshot_all (seed := seed) source live valid'
    (formals.nodup_iff.mp distinct) ok'
  have eq : t = u := by
    funext i
    by_cases mem : i ∈ gs.map Loan.formal
    · obtain ⟨g,seen,rfl⟩ := List.mem_map.mp mem
      obtain ⟨x,a,b⟩ := bound g seen
      obtain ⟨y,c,d⟩ := bound' g (perm.mem_iff.mp seen)
      rw [b,d,← a,← c]
    · rw [fixed i mem,fixed' i (mem ∘ formals.mem_iff.mpr)]
  rw [left,right,eq]

end Makoto.S1.Loans.Window
