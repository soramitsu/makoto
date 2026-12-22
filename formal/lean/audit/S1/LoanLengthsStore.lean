import LoanLengthsGate

/-! Take the next step after a bounds instruction. The store sees the
original array, writes through every enclosing record, and reads back
the new byte from the same index slot. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {ts : Table} {ls : Slots} {ps : List Proj} {p : Place}
  {i k : Nat} {s : Frame} {l : Layout} {ty : Schema.Ty}

theorem fields (ok : locate ts ps ty = some l) : ∀ q ∈ ps, ∃ j, q = .field j := by
  induction ps generalizing ty l with
  | nil => simp
  | cons q ps ih =>
    cases q <;> try contradiction
    cases ty <;> try contradiction
    rw [locate] at ok
    obtain ⟨d,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases d <;> try contradiction
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,done,_⟩ := Option.bind_eq_some_iff.mp ok
    intro t mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,rfl⟩
    · exact ih done t rest

theorem appendPath {v w : View} (only : ∀ q ∈ ps, ∃ j, q = .field j)
    (down : descend s v ps = some w) (tail : List Proj) :
    descend s v (ps ++ tail) = descend s w tail := by
  induction ps generalizing v with
  | nil => cases down; rfl
  | cons q ps ih =>
    obtain ⟨j,rfl⟩ := only _ List.mem_cons_self
    rw [List.cons_append,descend]
    rw [descend] at down
    split at down <;> try contradiction
    obtain ⟨x,seen,child⟩ := Option.bind_eq_some_iff.mp down
    simp only [seen,bind,Option.bind]
    exact ih (fun t m => only t (List.mem_cons_of_mem _ m)) child

def indexed (p : Place) (i : Nat) : Place := ⟨p.root,p.path ++ [.index i]⟩

theorem elementView (valid : Valid ts ls s) (path : layout ts ls p = some l)
    (live : occupied s p.root = true) (index : S1.index s i = some k)
    (inside : k < l.width) : ∃ v, view s (indexed p i) = some v := by
  obtain ⟨ty,decl,found⟩ := Option.bind_eq_some_iff.mp path
  obtain ⟨x,seen⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨v,xs,t,down,arr,len,_⟩ := descendArray found (valid _ _ _ decl seen) s some
  have bound : k < xs.length := len.symm ▸ inside
  simp only [view,indexed,seen,bind,Option.bind]
  rw [appendPath (fields found) down,descend,index]
  simp only [bind,Option.bind,arr,List.getElem?_eq_getElem bound]
  exact ⟨_,rfl⟩

def octet (x : UInt8) : Value := .num .u8 x.toNat

theorem fitsByte (x : UInt8) : Ty.u8.Fits x.toNat := by
  have small := x.toNat_lt
  change 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ 255
  omega

def Readback (s : Frame) (p : Place) (x : Value) :=
  ∃ v, readView s p = some v ∧ v.value = x

theorem store {loans : List Loan} (valid : Valid ts ls s) (path : layout ts ls p = some l)
    (live : occupied s p.root = true) (index : S1.index s i = some k)
    (inside : k < l.width) (different : i ≠ p.root)
    (dest : project ts ls (indexed p i) = some (.Int .U8))
    (free : writable loans p.root = true) (x : UInt8) :
    ∃ u, put ts ls loans s (indexed p i) (.const (octet x)) = some u ∧
      occupied u = occupied s ∧ (∀ j, j ≠ p.root → u j = s j) ∧
      Readback u (indexed p i) (octet x) := by
  obtain ⟨v,viewed⟩ := elementView valid path live index inside
  have good := viewTyped valid dest viewed
  have width : widthOK v.value (octet x) = true := by
    generalize v.value = current at *
    cases good
    rfl
  obtain ⟨_,_,proj⟩ := projected dest
  obtain ⟨r,src,down⟩ := Option.bind_eq_some_iff.mp viewed
  obtain ⟨q,link,atV⟩ := (supported proj).resolve down
  have focus : Focus s ⟨0,indexed p i,true,false⟩ q v.value := ⟨link,_,src,atV⟩
  have size := atV.transferWidth (sized width)
  let u := setSlot s p.root (some (q.put r (octet x)))
  have assignOk : assign s (indexed p i) (octet x) = some u := by
    change s p.root = some r at src
    simpa [u,replace,indexed,src] using focus.assigns size
  have frame : ∀ j, j ≠ p.root → u j = s j := fun _ ne => slot_frame _ _ ne
  refine ⟨u,?_,?_,frame,?_⟩
  · have can : source ls (.Int .U8) (.const (octet x)) = true := by
      simp [source,accepts,octet,Value.num,Mixed.machine,fitsByte]
    have fetches : fetch s (.const (octet x)) = some (octet x) := by
      simp [fetch,Mixed.moving,operand,octet,Value.num,Value.literal,fitsByte,guard]
    have agree : writable loans (indexed p i).root = true := free
    simp [put,dest,can,agree,viewed,fetches,width,assignOk,guard]
  · funext j
    by_cases eq : j = p.root
    · subst j
      change s p.root = some r at src
      simp [occupied,u,setSlot,src]
    · simp [occupied,frame j eq]
  · have moved : Linked u (indexed p i).path q := by
      apply link.align
      intro pr mem
      obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp path
      rcases List.mem_append.mp mem with old | last
      · obtain ⟨_,rfl⟩ := fields found _ old
        trivial
      · cases List.mem_singleton.mp last
        change S1.index u i = S1.index s i
        simp [S1.index,frame _ different]
    have root : u (indexed p i).root = some (q.put r (octet x)) := if_pos rfl
    have updated : Focus u ⟨0,indexed p i,true,false⟩ q (octet x) :=
      ⟨moved,_,root,atV.written size⟩
    obtain ⟨w,get,eq,_⟩ := updated.viewed root
    refine ⟨w,?_,eq⟩
    change view u (indexed p i) = some w at get
    rw [readView,get]
    simp only [bind,Option.bind,eq]
    rfl

end Makoto.S1.Loans.Nested.Borrow.Lengths
