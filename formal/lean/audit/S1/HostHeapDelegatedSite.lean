import HostHeapHandoffEntry

/-! Recover the checked transfer of a particular call in a decoded
    wrapper. A private callee can only be charged to a concrete site
    with the selected interface and a live source slot. -/
namespace Makoto.S1.HostReserve.Shared.Delegated
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


open Handoff

def exposed (p : Schema.Program) (i : Nat) (f : Func) :=
  f.isPublic || f.test || p.entry == some i

def choose (interfaces : List Interface) (p : Schema.Program) (f : Func) :
    Option (Interface × Alias.Body × Nat) := do
  let a ← interfaces.find? fun a => (check p f a).isSome
  let r ← check p f a
  guard (r.1.arm.any fun s => (user s.kind).isSome)
  return (a,r)

def linked (interfaces : List Interface) (p : Schema.Program) (id : Nat) :=
  (List.range p.fns.length).any fun i => (p.fns[i]?).any fun f =>
    exposed p i f && (choose interfaces p f).any fun (_,r,_) =>
      r.arm.any fun stmt => (user stmt.kind).any fun k => k.1 == id

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Alias.Body}
    {c i j : Nat} {ids : List Nat} {code : Block} {stmt : Stmt} {interfaces : List Interface}

theorem chosen (ok : choose interfaces p f = some (a,r,c)) :
    check p f a = some (r,c) := by
  simp only [choose,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,checked,_,_,rfl,rfl⟩ := ok
  exact checked

theorem locate (ok : cost p f a ids code = some c) (mem : stmt ∈ code)
    (called : user stmt.kind = some (i,j)) :
    ∃ slots n, send p f a slots i j = some n := by
  induction code generalizing c ids with
  | nil => contradiction
  | cons op tail ih =>
    simp only [Handoff.cost] at ok
    cases head : user op.kind with
    | none =>
      simp only [head,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨ns,_,_,more,_⟩ := ok
      rcases List.mem_cons.mp mem with rfl|there
      · rw [called] at head; contradiction
      · exact ih more there
    | some pair =>
      obtain ⟨k,l⟩ := pair
      simp only [head,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨n,checked,_,more,_⟩ := ok
      rcases List.mem_cons.mp mem with rfl|there
      · rw [called] at head
        cases head
        exact ⟨_,_,checked⟩
      · exact ih more there

/-- For every checked call, the recipient discharges its active frame
    before the caller continuation resumes with the other aliases. -/
def Transfers (p : Schema.Program) (f : Func) (a : Interface) (stmt : Stmt)
    (i j : Nat) (slots : List Nat) (body : Nat) : Prop :=
  stmt.kind = pass i j ∧ ∀ (o : Heap.Oracle) (fid tick ticks frames n : Nat) (ids : List Nat) (cell : Cell)
    (x y : Window) (k : Spine Window) (last : Scope) (rest : Block),
    machine.rest x = stmt::rest → machine.fetch x = some (stmt,y) →
    fits p false 64 a.ty cell.value = true → Good (Alias.handles f cell n ids slots) →
    tick+1+body ≤ ticks →
    Handoff.Run p f a o (pc fid y k [] (tick+1+body))
      (home (Alias.handles f cell n ids (slots.erase j))) last ticks frames →
    Handoff.Run p f a o (pc fid x k [] tick)
      (home (Alias.handles f cell n ids slots)) last ticks (frames+body+1)

theorem transfer (ok : check p f a = some (r,c)) (mem : stmt ∈ r.arm)
    (called : user stmt.kind = some (i,j)) :
    ∃ slots n, send p f a slots i j = some n ∧ Transfers p f a stmt i j slots n := by
  obtain ⟨slots,n,edge⟩ := locate (Handoff.selected ok).checked mem called
  refine ⟨slots,n,edge,direct called,?_⟩
  intro o fid tick ticks frames pos ids cell x y k last tail loc found fit valid room after
  obtain ⟨op,site,sp⟩ := stmt
  have exactOp : op = pass i j := direct called
  subst op
  exact Handoff.invoke loc found fit valid edge room after

#print axioms chosen
#print axioms locate
#print axioms transfer
end Makoto.S1.HostReserve.Shared.Delegated
