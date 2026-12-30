import SharedHeapSchedule

/-! A reference may reside in a task stack, in an unjoined result,
    or inside a published cell. Reuse the scheduler slot-count
    lemmas by mapping each occupied cell to a completed slot. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s t : State}
    {a b : Tasks.Pool Q V} {i j tag root : Nat}
    {q : Q} {m : Tasks.Machine Q V F} {spec : Tasks.Spec Q V}

abbrev Books (V : Type) := Tasks.Table (Tasks.Cell V)

def entry (c : Tasks.Cell V) : Tasks.Thread Unit (Tasks.Cell V) := .done 0 c

def asJobs (h : Books V) : Tasks.Table (Tasks.Thread Unit (Tasks.Cell V)) :=
  ⟨h.next,fun i => (h.read i).map entry⟩

def contents (read : Tasks.Cell V → List Nat) : View Unit (Tasks.Cell V) :=
  ⟨fun _ => [],read⟩

def count (read : Tasks.Cell V → List Nat) (h : Books V) (id : Nat) :=
  (contents read).count (asJobs h) id

def held (read : Tasks.Cell V → List Nat) : Option (Tasks.Cell V) → List Nat
  | none => []
  | some c => read c

variable {h : Books V} {read : Tasks.Cell V → List Nat}

theorem write (h : Books V) (i : Nat) (v : Option (Tasks.Cell V)) :
    asJobs (h.put i v) = (asJobs h).put i (v.map entry) := by
  simp only [asJobs,Tasks.Table.put]
  congr 1
  funext j
  split <;> rfl

theorem issued (h : Books V) (v : Tasks.Cell V) :
    asJobs (h.push v) = (asJobs h).push (entry v) := by
  simp only [asJobs,Tasks.Table.push,Tasks.Table.put]
  congr 1
  funext j
  split <;> rfl

theorem slots (read : Tasks.Cell V → List Nat) (v : Option (Tasks.Cell V)) :
    (contents read).ids (v.map entry) = held read v := by cases v <;> rfl

theorem replace (idx : j < h.next) (v : Option (Tasks.Cell V)) (id : Nat) :
    count read (h.put j v) id + (held read (h.read j)).count id =
    count read h id + (held read v).count id := by
  rw [count,write,count,← slots,← slots]
  exact put (a := asJobs h) (contents read) idx _ _

theorem create (h : Books V) (c : Tasks.Cell V) (id : Nat) :
    count read (h.push c) id = count read h id + (read c).count id := by
  rw [count,issued,count]
  exact push (contents read) _ _ id

def total (v : View Q V) (read : Tasks.Cell V → List Nat) (a : Tasks.Pool Q V) (id : Nat) :=
  v.count a.tasks id + count read a.cells id

structure Holds (view : View Q V) (read : Tasks.Cell V → List Nat) (s : State)
    (a : Tasks.Pool Q V) : Prop where
  good : Good s
  counts : ∀ id, s.refs.count id = total view read a id

#print axioms write
#print axioms issued
#print axioms slots
#print axioms replace
#print axioms create
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
