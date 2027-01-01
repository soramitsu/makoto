import WindowsScheduleContract
import WindowsScheduleUniversal

/-! Build the two input tapes from checked execution. The caller has
    one explicit yield immediately before its consuming join. The two
    orders differ at the fourth decision. Neither tape contains a
    next-task choice. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes} {result : JoinResults}
    {c : Codes Raw.Full.Value} {fuel : Nat}

abbrev Tape := List (Network.Answer Raw.Full.Value)
abbrev ExitLeaf := Explore.Leaf Raw.Window Raw.Full.Value

def parentTape (r : JoinResults) : Tape :=
  request true :: yesArm :: encode unit {} :: consume 2 ::
    supply unit r.parent.value r.parent.choices

def workerTape (r : JoinResults) : Tape := supply unit r.worker.value r.worker.choices

def tapes (r : JoinResults) (i : Nat) : Tape :=
  if i = 1 then parentTape r else if i = 2 then workerTape r else []

def turns (r : JoinResults) (early : Bool) : List Nat :=
  let n := if early then 3 else 4
  List.replicate n 1 ++ List.replicate (workerTape r).length 2 ++
    List.replicate ((parentTape r).length - n) 1

def exactExit (r : JoinResults) (z : ExitLeaf) : Bool :=
  match z.state.pool.stop,z.state.pool.log with
  | .returned v,[(1,.data w),(1,.unit),(1,.handle (some 2))] =>
    decide (v = r.parent.value ∧ w = r.worker.value ∧
      z.state.pool.spent = r.parent.state.ticks ∧ z.state.pool.next = 3 ∧
      (z.order = turns r true ∨ z.order = turns r false)) &&
      z.state.pool.rest.isEmpty && (z.state.stack 1).isNone && (z.state.stack 2).isNone &&
      (z.rest 1).isEmpty && (z.rest 2).isEmpty
  | _,_ => false

def Joined {C : Type} (r : JoinResults) (s : Network.System C Raw.Full.Value) : Prop :=
  s.pool.stop = .returned r.parent.value ∧
    s.pool.log = [(1,.data r.worker.value),(1,.unit),(1,.handle (some 2))] ∧
    s.pool.spent = r.parent.state.ticks ∧ s.pool.next = 3 ∧ s.pool.rest = [] ∧
    s.stack 1 = none ∧ s.stack 2 = none

theorem exactExit_sound {z : ExitLeaf} (ok : exactExit result z) :
    Joined result z.state ∧ (z.order = turns result true ∨ z.order = turns result false) ∧
    z.rest 1 = [] ∧ z.rest 2 = [] := by
  unfold exactExit at ok
  split at ok
  · rename_i v w stop log
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl,time,next,order⟩,empty⟩,root⟩,worker⟩,one⟩,two⟩ := ok
    exact ⟨⟨stop,log,time,next,empty,root,worker⟩,order,one,two⟩
  · contradiction

def verifySchedules (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes)
    (c : Codes Raw.Full.Value) (fuel : Nat) :
    Option (Schema.Program × Nat × JoinResults × List ExitLeaf) := do
  let (p,i,r) ← verifyYield bs depth b args input sizes
  let leaves ← Explore.verify bs depth b c fuel (tapes r)
  guard (leaves.all (exactExit r))
  return (p,i,r,leaves)

#print axioms exactExit_sound
end Makoto.S1.Cooperative.Network.Typed.Fork
