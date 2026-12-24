import BorrowTypes

/-! A local transition preserves the length of every present array and
the entire value of every shared formal. Moves occur only during the
subsequent binding of by-value parameters. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 3000000

def writable (loans : List Loan) (i : Nat) :=
  loans.all fun l => l.exclusive || i != l.formal

structure Keeps (loans : List Loan) (s t : Frame) : Prop where
  shape : ∀ i x, s i = some x → ∃ y, t i = some y ∧ SameSize x y
  shared : ∀ l ∈ loans, l.exclusive = false → t l.formal = s l.formal

variable {g : Context} {types : Table} {ls : Slots} {loans : List Loan}
  {s t u : Frame} {p : Place} {i : Nat} {a b : Schema.Ty} {x y : Value}
  {o : Operand} {l : Loan}

theorem Keeps.refl : Keeps loans s s :=
  ⟨fun _ _ h => ⟨_,h,unchanged⟩,fun _ _ _ => rfl⟩

theorem Keeps.trans (h : Keeps loans s t) (k : Keeps loans t u) : Keeps loans s u := by
  constructor
  · intro i x eq
    obtain ⟨_,seen,first⟩ := h.shape i x eq
    obtain ⟨_,last,second⟩ := k.shape i _ seen
    exact ⟨_,last,sizes first second⟩
  exact fun l mem ex => (k.shared l mem ex).trans (h.shared l mem ex)

theorem update (valid : Valid types ls s) (slot : localTy ls i = some a)
    (ok : Typed types a y) (can : writable loans i = true)
    (same : ∀ x, s i = some x → SameSize x y) :
    Valid types ls (setSlot s i (some y)) ∧ Keeps loans s (setSlot s i (some y)) := by
  refine ⟨?_,?_,?_⟩
  · intro j ty v decl seen
    by_cases eq : j = i
    · subst j
      cases slot.symm.trans decl
      simp [setSlot] at seen
      exact seen ▸ ok
    exact valid _ _ _ decl ((slot_frame _ _ eq).symm.trans seen)
  · intro j v old
    by_cases eq : j = i
    · subst j
      exact ⟨y,if_pos rfl,same _ old⟩
    exact ⟨_,(slot_frame _ _ eq).trans old,unchanged⟩
  · intro l mem ex
    have diff : i ≠ l.formal := by simpa [ex] using List.all_eq_true.mp can l mem
    exact slot_frame _ _ diff.symm

def accepts : Schema.Ty → Value → Bool
  | .Unit,.unit | .Bool,.scalar (.flag _) => true
  | .Int k,.scalar (.num ty n) => decide (ty = Mixed.machine k) && decide (ty.Fits n)
  | _,_ => false

theorem accepted (ok : accepts a x = true) : Typed types a x := by
  unfold accepts at ok
  split at ok
  · exact .unit
  · exact .bool
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,fits⟩ := ok
    exact .int fits
  · contradiction

def source (ls : Slots) (a : Schema.Ty) : Operand → Bool
  | .const v => accepts a v
  | .move i | .copy i => decide (localTy ls i = some a)

theorem sourceTyped (valid : Valid types ls s) (ok : source ls a o = true)
    (ran : operand s o = some (x,t)) : Typed types a x := by
  cases o with
  | const v =>
    rw [operand] at ran
    split at ran <;> cases ran
    exact accepted ok
  | copy i | move i =>
    rw [operand] at ran
    obtain ⟨_,read,next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,slot,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    first | cases next | split at next <;> cases next
    exact valid _ _ _ (of_decide_eq_true (show decide (localTy ls i = some a) = true from ok)) slot

def fetch (s : Frame) (o : Operand) : Option Value := do
  guard (Mixed.moving o).isNone
  return (← operand s o).1

theorem fetched (ok : fetch s o = some x) : operand s o = some (x,s) := by
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨v,f⟩,ran,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases o with
  | move => contradiction
  | const =>
    rw [operand] at ran
    split at ran <;> cases ran
    rename_i live
    rw [operand,if_pos live]
  | copy =>
    obtain ⟨_,slot,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    rw [operand,slot]; rfl

def put (types : Table) (ls : Slots) (loans : List Loan) (s : Frame) (p : Place) (o : Operand) :
    Option Frame := do
  let dst ← project types ls p
  guard (source ls dst o && writable loans p.root)
  let before ← view s p
  let v ← fetch s o
  guard (widthOK before.value v)
  assign s p v

theorem placed (valid : Valid types ls s) (ok : put types ls loans s p o = some t) :
    (∃ x, operand s o = some (x,s) ∧ assign s p x = some t) ∧
    Valid types ls t ∧ Keeps loans s t := by
  obtain ⟨_,target,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,can,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,viewed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,fetchedX,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,width,written⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at can width
  split at can <;> try contradiction
  split at width <;> try contradiction
  rename_i c size
  obtain ⟨src,free⟩ := Bool.and_eq_true_iff.mp c
  have got := fetched fetchedX
  refine ⟨⟨_,got,written⟩,?_⟩
  obtain ⟨_,slot,proj⟩ := projected target
  obtain ⟨r,read,down⟩ := Option.bind_eq_some_iff.mp viewed
  obtain ⟨q,link,found⟩ := (supported proj).resolve down
  have focus : Focus s ⟨0,p,true,false⟩ q v.value := ⟨link,_,read,found⟩
  have unchangedWidth := sized size
  have matchWidth := found.transferWidth unchangedWidth
  have typed := (proj.image link found (valid _ _ _ slot read)).2 _ matchWidth
    (sourceTyped valid src got)
  have replaceEq : assign s p x = some (setSlot s p.root (some (q.put r x))) := by
    simpa [replace,read] using focus.assigns matchWidth
  cases written.symm.trans replaceEq
  exact update valid slot typed free (fun _ seen => by cases read.symm.trans seen; exact whole found unchangedWidth)

end Makoto.S1.Loans.Nested.Borrow
