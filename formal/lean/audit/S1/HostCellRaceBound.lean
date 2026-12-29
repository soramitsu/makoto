import HostCellRaceProgram

/-! One theorem for the complete scheduler tree from the inspected
    constructor pool. Denials force the exact exit. On both grants
    the first worker service may use any admitted host replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum

def Bound (m : Mutex.Machine) (a : Table) (n : Nat) (dest : State) :=
  (∀ (path : Nat → State) ids k, path 0 = .running a → Decision.Run m path ids k → k ≤ n) ∧
  ∀ y, Tasks.Reachable m (.running a) y →
    Tasks.Reachable m y dest ∧ (Stopped m y ↔ y = dest)

variable {m : Mutex.Machine} {x : State} {r : Table} {n : Nat}
    {bs : List UInt8} {p : Schema.Program} {s : Chain}

theorem follows (h : Forced m r n x) {path : Nat → State} {ids : Nat → Nat} {k : Nat}
    (beg : path 0 = .running r) (run : Decision.Run m path ids k) (len : k ≤ n) :
    Tasks.Reachable m (path k) x := by
  induction h with
  | start =>
    obtain rfl : k = 0 := by omega
    rw [beg]
    exact .refl
  | @step j a t prior unique ih =>
    by_cases le : k ≤ j
    · exact .step (ih le) ((unique _).mpr rfl)
    obtain rfl : k = j+1 := by omega
    rw [Forced.agrees (.step prior unique) path beg (fun i lt => (run i lt).move)]
    exact .refl

theorem denied (h : Forced m r n x) (stop : Stopped m x) : Bound m r n x := by
  have le : ∀ (path : Nat → State) ids k, path 0 = .running r → Decision.Run m path ids k → k ≤ n := by
    intro path ids k start run
    apply Nat.le_of_not_lt
    intro long
    have last := h.agrees path start (fun i lt => (run i (by omega)).move)
    have beyond := (run n long).move
    rw [last] at beyond
    exact stop _ beyond
  refine ⟨le,?_⟩
  intro y reached
  obtain ⟨k,path,ids,start,run,rfl⟩ := Decision.scheduled reached
  have ok := le path ids k start run
  refine ⟨follows h start run ok,?_,fun eq => eq.symm ▸ stop⟩
  intro halted
  obtain ⟨lo,eq⟩ := Decision.follows h run start halted
  rwa [Nat.le_antisymm ok lo]

def turns (o : Heap.Oracle) := if o 0 && o 1 then 13 else if o 0 then 6 else 3

theorem fromBytes (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∀ tape o, Bound (system p tape o) s.firstPool (turns o) (Decision.verdict o) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound inspected
  refine ⟨same,?_⟩
  intro tape o
  unfold turns Decision.verdict
  split
  · rename_i both
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    exact settles (grants inspected ok checked tape o one two)
  · rename_i no
    obtain ⟨_,input⟩ := checked.inspect
    have before := prelude input o (service p (Prefix.action p) tape)
    rw [if_neg no] at before
    exact denied before (by intro _ step; cases step)

#print axioms denied
#print axioms fromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
