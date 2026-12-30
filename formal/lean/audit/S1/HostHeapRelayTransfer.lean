import HostHeapRelayState

/-! The callee receives just its moved handle. The other handles
    are shifted away from all its locals. Its single result can use
    the consumed slot or any other vacant slot of the caller. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {a : Interface} {d i j n : Nat}
    {cell : Cell} {ids saved slots more : List Nat} {chain : List Link} {op : StmtKind}

def pending (chain : List Link) (saved slots : List Nat) (j : Nat) :=
  slots.erase j ++ hidden saved chain

theorem pushed (idx : p.fns[i]? = some g) (space : 0 < g.locals.length)
    (on : j ∈ slots) (off : d ∉ slots.erase j) (small : d < (current f chain).locals.length)
    (safe : Good (held f chain cell n ids saved slots).mem) :
    let before := held f chain cell n ids saved slots
    let child := held f (⟨g,d⟩::chain) cell n ids (pending chain saved slots j) [0]
    let parent := held f chain cell n ids saved (d::slots.erase j)
    invoke p f before d i j = some child ∧ SharedHeap.Kept before.mem child.mem ∧
      Good parent.mem ∧ before.mem.data.store.retired = [] := by
  have transfer := Handoff.pushed idx space (List.mem_append_left (hidden saved chain) on)
    (show Good (handles (layout f chain) cell n ids (slots ++ hidden saved chain)) from safe)
  simp only [List.erase_append_left _ on] at transfer
  obtain ⟨ran,kept,rest,paid⟩ := transfer
  refine ⟨?_,kept,?_,paid⟩
  · unfold invoke
    dsimp only [held]
    rw [ran]
    rfl
  obtain ⟨inventory,unique,bound⟩ := Handoff.valid.mp rest
  change Good (handles (layout f chain) cell n ids (d::(slots.erase j ++ hidden saved chain)))
  apply Handoff.valid.mpr
  refine ⟨inventory,List.nodup_cons.mpr ⟨?_,unique⟩,?_⟩
  · exact fun hit => (List.mem_append.mp hit).elim off (outside small)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact Nat.lt_of_lt_of_le small (size _ _)
    exact bound x mem

theorem effectAtSlot (ok : nextSlots p (current f chain) a slots op = some more)
    (fit : fits p false 64 a.ty cell.value = true) (o : Heap.Oracle) :
    effect p (current f chain) a o (held f chain cell n ids saved slots).mem op =
      some (held f chain cell n ids saved more).mem ∧
      (held f chain cell n ids saved slots).mem.data.store.retired = [] := by
  cases chain with
  | nil =>
    obtain ⟨active,_,_,_,_,empty⟩ :=
      Alias.progress (n := n) (ids := ids) ok fit o 0 ⟨0,0,0⟩
    simpa only [held,layout,hidden,List.append_nil] using And.intro active empty
  | cons link tail =>
    exact Handoff.suspended (f := layout f tail) (g := link.fn) ok fit

#print axioms pushed
#print axioms effectAtSlot
end Makoto.S1.HostReserve.Shared.Relay
