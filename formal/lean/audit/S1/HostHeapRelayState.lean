import HostHeapHandoffSuspended

/-! Each outstanding call records the recipient declaration and the
    return destination in its caller. Active locals come first, followed
    by all parked caller slots in the order of the control stack. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Link where
  fn : Func
  dst : Nat

structure Scope where
  chain : List Link
  mem : State

def layout (f : Func) : List Link → Func
  | [] => f
  | link::tail => Handoff.layout (layout f tail) (some link.fn)

def current (f : Func) : List Link → Func
  | [] => f
  | link::_ => link.fn

def hidden (saved : List Nat) : List Link → List Nat
  | [] => []
  | link::_ => parked link.fn saved

def home (s : State) : Scope := ⟨[],s⟩

def held (f : Func) (chain : List Link) (cell : Cell) (n : Nat)
    (ids saved slots : List Nat) : Scope :=
  ⟨chain,handles (layout f chain) cell n ids (slots ++ hidden saved chain)⟩

def pass (d i j : Nat) : StmtKind := .Call (some d) (.Fn i) [.Value (.Move j)] []

def route (p : Schema.Program) : StmtKind → Option (Nat × Nat × Nat)
  | .Call (some d) (.Fn i) [.Value (.Move j)] [] =>
    if (p.fns[i]?).any fun g => g.body.isSome then some (d,i,j) else none
  | _ => none

def invoke (p : Schema.Program) (f : Func) (s : Scope) (d i j : Nat) : Option Scope := do
  let sc ← Handoff.push p (layout f s.chain) s.mem i j
  let g ← sc.child
  return ⟨⟨g,d⟩::s.chain,sc.mem⟩

def restore (parent g : Func) (s : State) (d x : Nat) : Option State := do
  let [.active slot rest cell] := s.cells | none
  guard (slot = x ∧ x < g.locals.length ∧ ∀ i ∈ rest, g.locals.length ≤ i)
  let saved := rest.map (· - g.locals.length)
  guard (d < parent.locals.length ∧ d ∉ saved ∧ s.data.store.ids = [] ∧ s.data.store.retired = [])
  return ⟨{s.data with store := blank parent},[.active d saved cell]⟩

variable {p : Schema.Program} {f g : Func} {a : Interface} {d x i j n : Nat}
    {cell : Cell} {ids saved slots more : List Nat} {chain : List Link} {op : StmtKind}

theorem routed (pick : route p op = some (d,i,j)) : op = pass d i j := by
  unfold route at pick
  split at pick <;> try contradiction
  split at pick <;> try contradiction
  cases pick
  rfl

theorem intrinsic (ok : nextSlots p g a slots op = some more) : route p op = none := by
  unfold nextSlots at ok
  split at ok <;> first | rfl | contradiction

theorem size (f : Func) (chain : List Link) :
    (current f chain).locals.length ≤ (layout f chain).locals.length := by
  cases chain <;> simp [current,layout,Handoff.layout]

theorem outside (small : d < (current f chain).locals.length) : d ∉ hidden saved chain := by
  cases chain with
  | nil => simp [hidden]
  | cons link tail => exact fun mem => Nat.not_le_of_lt small (Handoff.offset mem)

theorem restored (safe : Good (handles f cell n ids (d::saved))) (small : x < g.locals.length) :
    let s := (Handoff.inside f g cell n ids saved [x]).mem
    let t := handles f cell n ids (d::saved)
    restore f g s d x = some t ∧ SharedHeap.Kept s t ∧ s.data.store.retired = [] := by
  obtain ⟨_,unique,room⟩ := Handoff.valid.mp safe
  have fresh := (List.nodup_cons.mp unique).1
  have within := room _ List.mem_cons_self
  refine ⟨?_,⟨safe,?_⟩,rfl⟩
  · simp [restore,Handoff.inside,handles,small,within,fresh,parked,blank,Store.ids,
      Full.empty,Value.owners,Kind.owns,Function.comp_def,guard]
  simp only [Handoff.inside,Handoff.account]
  exact .refl _

#print axioms restored
end Makoto.S1.HostReserve.Shared.Relay
