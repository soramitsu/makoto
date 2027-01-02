import WindowsInvocationScript

/-! Check delivery, time and consumption of the actual typed tapes.
    On refusal the parent must run alone and cannot publish a handle.
    Neither outcome leaves a worker waiting for reclamation. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Draws

def spent : Script Raw.Full.Value → Bool
  | .done => true
  | _ => false

def observed (r : JoinResults) (no : Denial) (z : Final) : Bool :=
  match z.bits,z.state.pool.stop,z.state.pool.log with
  | [true],.returned v,[(1,.data w),(1,.unit),(1,.handle (some 2))] =>
    decide (v = r.parent.value ∧ w = r.worker.value ∧
      z.state.pool.spent = r.parent.state.ticks ∧ z.state.pool.next = 3 ∧
      (z.order = turns r true ∨ z.order = turns r false)) &&
      z.state.pool.rest.isEmpty && (z.state.stack 1).isNone && (z.state.stack 2).isNone &&
      spent (z.rest 1) && spent (z.rest 2)
  | [false],.returned v,[(1,.handle none)] =>
    decide (v = no.out.value ∧ z.state.pool.spent = no.out.state.ticks ∧ z.state.pool.next = 2 ∧
      z.order = List.replicate (Declined.replies false [] no.out).length 1) &&
      z.state.pool.rest.isEmpty && (z.state.stack 1).isNone && (z.state.stack 2).isNone &&
      spent (z.rest 1)
  | _,_,_ => false

def Refused {C : Type} (no : Denial) (s : System C Raw.Full.Value) : Prop :=
  s.pool.stop = .returned no.out.value ∧ s.pool.log = [(1,.handle none)] ∧
    s.pool.spent = no.out.state.ticks ∧ s.pool.next = 2 ∧ s.pool.rest = [] ∧
    s.stack 1 = none ∧ s.stack 2 = none

def FinalState {C : Type} (g : Bool) (r : JoinResults) (no : Denial) (s : System C Raw.Full.Value) :=
  if g then Joined r s else Refused no s

def Order (g : Bool) (r : JoinResults) (no : Denial) (ids : List Nat) :=
  if g then ids = turns r true ∨ ids = turns r false
  else ids = List.replicate (Declined.replies false [] no.out).length 1

variable {r : JoinResults} {no : Denial} {g : Bool} {z : Final}
    {rest : Explore.Tapes Raw.Full.Value}

theorem spentPlain {xs : Tape} (ok : spent (Draws.plain xs) = true) : xs = [] := by
  cases xs <;> first | rfl | contradiction

theorem observedExit (ok : observed r no (Draws.erase z) = true) (bits : z.bits = [g])
    (left : z.rest = pack rest) :
    FinalState g r no z.state ∧ Order g r no z.order ∧
    rest 1 = [] ∧ (g = true → rest 2 = []) := by
  change observed r no z = true at ok
  unfold observed at ok
  rw [bits,left] at ok
  cases g <;> split at ok <;> try contradiction
  · rename_i v stop log
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨⟨rfl,time,next,order⟩,empty⟩,root⟩,worker⟩,one⟩ := ok
    exact ⟨⟨stop,log,time,next,empty,root,worker⟩,order,spentPlain one,nofun⟩
  · rename_i v w stop log
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl,time,next,order⟩,empty⟩,root⟩,worker⟩,one⟩,two⟩ := ok
    exact ⟨⟨stop,log,time,next,empty,root,worker⟩,order,spentPlain one,fun _ => spentPlain two⟩

#print axioms spentPlain
#print axioms observedExit
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
