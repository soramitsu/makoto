import WindowsPausesRunOrders

/-! The reverse delivery log records each yield exactly once, between
    publication of the handle and delivery of the worker value. A
    refused launch consumes only the original fallback answers. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
open Invocation (Final Denial Refused spent spentPlain)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Log := List (Nat × Network.Reply Raw.Full.Value)

def acknowledgments (k : Nat) : Log :=
  List.replicate k (1,.unit) ++ [(1,.handle (some 2))]

def matchesLog : Nat → Log → Bool
  | 0,[(1,.handle (some 2))] => true
  | k+1,(1,.unit)::xs => matchesLog k xs
  | _,_ => false

theorem logIff {k : Nat} {xs : Log} : matchesLog k xs = true ↔ xs = acknowledgments k := by
  induction k generalizing xs with
  | zero =>
    constructor
    · intro ok
      rw [matchesLog.eq_def] at ok
      split at ok <;> first | rfl | contradiction
    · rintro rfl
      rfl
  | succ k ih =>
    rw [show acknowledgments (k+1) = (1,.unit) :: acknowledgments k from
      by simp [acknowledgments,List.replicate_succ]]
    constructor
    · intro ok
      rw [matchesLog.eq_def] at ok
      split at ok <;> try contradiction
      simp_all only [Nat.succ.injEq, List.cons.injEq, true_and]
    · rintro rfl
      rw [matchesLog]
      exact ih.mpr rfl

def observed (k : Nat) (r : JoinResults) (no : Denial) (z : Final) : Bool :=
  match z.bits,z.state.pool.stop,z.state.pool.log with
  | [true],.returned v,(1,.data w)::xs =>
    decide (v = r.parent.value ∧ w = r.worker.value ∧
      z.state.pool.spent = r.parent.state.ticks ∧ z.state.pool.next = 3) &&
      matchesLog k xs && acceptedOrder k r z.order &&
      z.state.pool.rest.isEmpty && (z.state.stack 1).isNone && (z.state.stack 2).isNone &&
      spent (z.rest 1) && spent (z.rest 2)
  | [false],.returned v,[(1,.handle none)] =>
    decide (v = no.out.value ∧ z.state.pool.spent = no.out.state.ticks ∧ z.state.pool.next = 2 ∧
      z.order = List.replicate (Declined.replies false [] no.out).length 1) &&
      z.state.pool.rest.isEmpty && (z.state.stack 1).isNone && (z.state.stack 2).isNone &&
      spent (z.rest 1)
  | _,_,_ => false

def Joined {C : Type} (k : Nat) (r : JoinResults) (s : System C Raw.Full.Value) :=
  s.pool.stop = .returned r.parent.value ∧
    s.pool.log = (1,.data r.worker.value) :: acknowledgments k ∧
    s.pool.spent = r.parent.state.ticks ∧ s.pool.next = 3 ∧ s.pool.rest = [] ∧
    s.stack 1 = none ∧ s.stack 2 = none

def FinalState {C : Type} (k : Nat) (g : Bool) (r : JoinResults) (no : Denial)
    (s : System C Raw.Full.Value) :=
  if g then Joined k r s else Refused no s

def Order (k : Nat) (g : Bool) (r : JoinResults) (no : Denial) (ids : List Nat) :=
  if g then 0 < (workerTape r).length ∧ ∃ j, j ≤ k ∧ ids = turns k r j
  else ids = List.replicate (Declined.replies false [] no.out).length 1

variable {k : Nat} {r : JoinResults} {no : Denial} {g : Bool} {z : Final}
    {rest : Explore.Tapes Raw.Full.Value}

theorem observedExit (ok : observed k r no (Draws.erase z) = true) (bits : z.bits = [g])
    (left : z.rest = Draws.pack rest) :
    FinalState k g r no z.state ∧ Order k g r no z.order ∧
    rest 1 = [] ∧ (g = true → rest 2 = []) := by
  change observed k r no z = true at ok
  unfold observed at ok
  rw [bits,left] at ok
  cases g <;> split at ok <;> try contradiction
  · rename_i v stop log
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨⟨rfl,time,next,order⟩,empty⟩,root⟩,worker⟩,one⟩ := ok
    exact ⟨⟨stop,log,time,next,empty,root,worker⟩,order,spentPlain one,nofun⟩
  · rename_i v w xs stop log
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl,time,next⟩,acks⟩,order⟩,empty⟩,root⟩,worker⟩,one⟩,two⟩ := ok
    rw [logIff.mp acks] at log
    exact ⟨⟨stop,log,time,next,empty,root,worker⟩,acceptedOrderIff.mp order,
      spentPlain one,fun _ => spentPlain two⟩

#print axioms logIff
#print axioms observedExit
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
