import HostHeapExportInputs

/-! Match a live side-table entry to its exact declaration, input and
    allocation response. Removing any pending option leaves all other
    receipts unchanged. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def Issued (p : Schema.Program) (a : Interface) (o : Heap.Oracle) (args : List Full.Value)
    (base : Nat) (u : Pending) (c : Option Cell) : Prop :=
  ∃ x, args[u.src]? = some x ∧ fits p false 64 a.ty x = true ∧ x.live = true ∧
    c.map (·.value) = (if o (base + u.draw) then some x else none) ∧
    Receipt p a u.callee o (base + u.draw) (.sharedTryNew x)
      (.allocated (c.map (·.value))) (base + u.draw + 1)

def Matches (p : Schema.Program) (a : Interface) (o : Heap.Oracle) (args : List Full.Value)
    (base : Nat) : List Pending → List Entry → Prop
  | [],[] => True
  | u::us,.pending d c::rest => d = u.dst ∧ Issued p a o args base u c ∧ Matches p a o args base us rest
  | _,_ => False

structure Aligned (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (args : List Full.Value) (base : Nat) (r : Inventory) (s : State) : Prop where
  good : Good s
  left : Remaining f args r.unused s.data.store.locals
  matched : Matches p a o args base r.openCells s.cells
  next : s.data.next = base + r.draws

variable {p : Schema.Program} {a : Interface} {o : Heap.Oracle} {args : List Full.Value}
  {base d : Nat} {xs : List Pending} {es : List Entry}

theorem Matches.roots (h : Matches p a o args base xs es) :
    es.flatMap Entry.roots = xs.map Pending.dst := by
  induction xs generalizing es with
  | nil => cases es <;> first | rfl | contradiction
  | cons u us ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      cases e <;> try contradiction
      obtain ⟨rfl,_,rest⟩ := h
      simp [Entry.roots,ih rest]

theorem Matches.pick (h : Matches p a o args base xs es) (mem : d ∈ xs.map Pending.dst) :
    ∃ c rest, SharedHeap.pick d es = some (.pending d c,rest) ∧
      Matches p a o args base (xs.eraseP fun u => d == u.dst) rest := by
  induction xs generalizing es with
  | nil => contradiction
  | cons u us ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      cases e with
      | active => contradiction
      | pending n c =>
        obtain ⟨rfl,present,rest⟩ := h
        by_cases here : d = u.dst
        · subst d
          exact ⟨c,es,by simp [SharedHeap.pick,Entry.roots],by simpa using rest⟩
        have later : d ∈ us.map Pending.dst := by simpa [here] using mem
        obtain ⟨cell,left,found,more⟩ := ih rest later
        refine ⟨cell,.pending u.dst c::left,by simp [SharedHeap.pick,Entry.roots,here,found],?_⟩
        simpa [here,Matches] using And.intro present more

theorem Matches.single {u : Pending} (h : Matches p a o args base [u] es) :
    ∃ c, es = [.pending u.dst c] ∧ Issued p a o args base u c := by
  cases es with
  | nil => contradiction
  | cons e es =>
    cases e <;> try contradiction
    obtain ⟨rfl,yes,tail⟩ := h
    cases es <;> try contradiction
    exact ⟨_,rfl,yes⟩

#print axioms Matches.pick
#print axioms Matches.single
end Makoto.S1.HostReserve.Shared.Export
