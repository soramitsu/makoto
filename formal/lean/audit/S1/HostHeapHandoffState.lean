import HostHeapAliasContract

/-! Two disjoint local ranges in the same Shared owner table. During
    a call the active range belongs to the callee. Suspended caller
    slots use the range immediately above it. -/
namespace Makoto.S1.HostReserve.Shared.Handoff
open Schema Raw Full Raw.Full.SharedHeap Alias
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


structure Scope where
  child : Option Func
  mem : State

def layout (f : Func) : Option Func → Func
  | none => f
  | some g => {g with locals := g.locals ++ f.locals}

def parked (g : Func) (xs : List Nat) := xs.map (g.locals.length + ·)

def home (s : State) : Scope := ⟨none,s⟩

def inside (f g : Func) (cell : Cell) (n : Nat) (ids saved slots : List Nat) : Scope :=
  ⟨some g,handles (layout f (some g)) cell n ids (slots ++ parked g saved)⟩

def pass (i j : Nat) : StmtKind := .Call none (.Fn i) [.Value (.Move j)] []

def push (p : Schema.Program) (f : Func) (s : State) (i j : Nat) : Option Scope := do
  let g ← p.fns[i]?
  let [.active h rest cell] := s.cells | none
  guard (j ∈ h::rest ∧ s.data.store.ids = [] ∧ s.data.store.retired = [])
  let saved := parked g ((h::rest).erase j)
  return ⟨some g,⟨{s.data with store := blank (layout f (some g))},[.active 0 saved cell]⟩⟩

def restore (f g : Func) (s : State) : Option Scope := do
  guard (s.data.store.ids = [] ∧ ∀ j ∈ s.roots, g.locals.length ≤ j)
  let cells ← match s.cells with
    | [] => some []
    | [.active j js cell] =>
      some [.active (j-g.locals.length) (js.map (·-g.locals.length)) cell]
    | _ => none
  return home ⟨{s.data with store := blank f s.data.store.retired},cells⟩

variable {p : Schema.Program} {f g : Func} {n i j : Nat} {slots saved ids : List Nat}
    {cell : Cell}

theorem account :
    (handles f cell n ids slots).books = cell.ids ++ ids := by
  cases slots <;> simp [handles,Alias.ended,State.books,blank,Store.inventory,Store.ids,
    Full.empty,Value.owners,Kind.owns,Entry.ids]

theorem valid :
    Good (handles f cell n ids slots) ↔
      (cell.ids ++ ids).Nodup ∧ slots.Nodup ∧ ∀ j ∈ slots, j < f.locals.length := by
  have vacant : ∀ j, Vacant (handles f cell n ids slots).data.store j ↔ j < f.locals.length := by
    intro j
    simp [Vacant,Alias.view.2.2.2.2,blank,List.getElem?_replicate]
  constructor
  · intro h
    exact ⟨account ▸ h.owners,by simpa only [Alias.view.1] using h.unique,
      fun j mem => (vacant j).mp (h.holes j (by rw [Alias.view.1]; exact mem))⟩
  · rintro ⟨owners,unique,room⟩
    refine ⟨by rw [account]; exact owners,by rw [Alias.view.1]; exact unique,?_⟩
    intro j mem
    rw [Alias.view.1] at mem
    exact (vacant j).mpr (room j mem)

private theorem distinct (g : Func) (ok : saved.Nodup) : (parked g saved).Nodup := by
  induction saved with
  | nil => simp [parked]
  | cons j rest ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp ok
    exact List.nodup_cons.mpr ⟨by simp [first],ih tail⟩

theorem offset (on : j ∈ parked g saved) : g.locals.length ≤ j := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp on
  omega

theorem pushed (fn : p.fns[i]? = some g) (space : 0 < g.locals.length)
    (on : j ∈ slots) (safe : Good (handles f cell n ids slots)) :
    let s := handles f cell n ids slots
    let child := inside f g cell n ids (slots.erase j) [0]
    push p f s i j = some child ∧ SharedHeap.Kept s child.mem ∧
    Good (handles f cell n ids (slots.erase j)) ∧ s.data.store.retired = [] := by
  obtain ⟨ok,unique,room⟩ := valid.mp safe
  have tail := unique.erase j
  refine ⟨?_,⟨(valid (n := n) (f := layout f (some g)) (slots := 0::parked g (slots.erase j))).mpr ⟨ok,?_,?_⟩,?_⟩,valid.mpr ⟨ok,tail,
    fun _ mem => room _ (List.mem_of_mem_erase mem)⟩,?_⟩
  · cases slots with
    | nil => contradiction
    | cons h rest =>
      simp [push,fn,handles,blank,Store.ids,Full.empty,Value.owners,Kind.owns,on,guard,inside]
  · exact List.nodup_cons.mpr ⟨fun hit => (Nat.not_le_of_lt space) (offset hit),distinct g tail⟩
  · intro k mem
    simp only [List.mem_cons] at mem
    change k < (g.locals ++ f.locals).length
    rw [List.length_append]
    rcases mem with rfl|mem
    · omega
    obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem
    exact Nat.add_lt_add_left (room m (List.mem_of_mem_erase here)) _
  · simp only [inside,account];exact .refl _
  · cases slots <;> first | rfl | contradiction

theorem restored (safe : Good (handles f cell n ids saved)) :
    let s := inside f g cell n ids saved []
    let t := handles f cell n ids saved
    restore f g s.mem = some (home t) ∧ SharedHeap.Kept s.mem t ∧
    s.mem.data.store.retired = t.data.store.retired := by
  refine ⟨?_,⟨safe,?_⟩,?_⟩
  · have high (j) (on : j ∈ parked g saved) := offset on
    simp only [restore,inside,List.nil_append,Alias.view.1]
    cases saved with
    | nil => simp [parked,handles,Alias.ended,blank,Store.ids,Full.empty,Value.owners,Kind.owns,home,guard]
    | cons j js =>
      simp [high,handles,parked,blank,Store.ids,Full.empty,Value.owners,Kind.owns,home,guard,
        Function.comp_def]
  · simp only [inside,account];exact .refl _
  · cases saved <;> rfl

#print axioms account
#print axioms valid
#print axioms pushed
#print axioms restored
end Makoto.S1.HostReserve.Shared.Handoff
