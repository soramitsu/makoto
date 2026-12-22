import BranchExecution

/-! The observed expressions have no free data slots. A relative target
retains both the displacement literal and any final 64-bit mask. Link
writes use their own immediate. A return takes its value from X_read. -/
namespace NiuePay.BranchOperands
open RetailDecode (Registers)
open SailControl (Plan readX)
open Trajectory.Dispatch (Origin)
open Effects (Event)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

structure Relative where
  delta : Nat
  masked : Bool
  deriving DecidableEq

def add (pc n : Nat) := (pc%2^64+n)%2^64

def Relative.read (pc : Nat) (x : Relative) :=
  if x.masked then RetailDecode.cut (add pc x.delta) 64 else add pc x.delta

theorem addition (pc n : Nat) : add pc n = Body.nextPC pc n := by
  simp only [Body.nextPC,add,Nat.mod_add_mod]

theorem destination (pc : Nat) (x : Relative) : x.read pc = Body.nextPC pc x.delta := by
  simp [Relative.read,SailControl.trunc,addition,Body.nextPC]

inductive Program where
  | flags (target : Relative) (cond : Nat)
  | compare (target : Relative) (i width : Nat) (zero : Bool)
  | test (target : Relative) (i width pos : Nat) (want : Bool)
  | jump (target : Relative)
  | call (target : Relative) (i width delta : Nat)
  | ret (i width btype : Nat)
  deriving DecidableEq

def branch (a : Nat) (kind : Nat) (conditional : Bool) : Event :=
  (.BranchTo,[a,kind,conditional.toNat])

def choose (pc : Nat) (x : Relative) (test : Event) (yes : Bool) : List Event :=
  [test,if yes then branch (x.read pc) 128 true else (.BranchNotTaken,[128,1])]

/-- Evaluate the original operand expressions in execution order. No
reference plan or effect tree is an argument. -/
def eval (o : Origin) (r : Registers) (pc : Nat) : Program → Option (List Event)
  | .flags x d => (Condition.checkFlags o (r 32) d).map (choose pc x (.ConditionHolds,[d]))
  | .compare x i w z =>
      some (choose pc x (.X_read,[i,w]) ((readX r i w == 0) == z))
  | .test x i w b v =>
      some (choose pc x (.X_read,[i,w]) ((readX r i w).testBit b == v))
  | .jump x => some [branch (x.read pc) 128 false]
  | .call x i w k => some [(.X_set,[i,w,add pc k]),branch (x.read pc) 129 false]
  | .ret i w b =>
      some [(.X_read,[i,w]),(.BTypeNext,[b]),branch (readX r i w) 130 false]

/-- Static relationship to the independently computed plan. Refuse
unrecognised link writes and widths. -/
def plan (pc : Nat) : Program → Option Plan
  | .flags x d => some (.flags (Body.nextPC pc x.delta) d)
  | .compare x i w z => some (.compare (Body.nextPC pc x.delta) i w z)
  | .test x i 32 b true => some (.test (Body.nextPC pc x.delta) i b)
  | .jump x => some (.jump (Body.nextPC pc x.delta) false)
  | .call x 30 64 4 => some (.jump (Body.nextPC pc x.delta) true)
  | .ret 30 64 0 => some .ret
  | _ => none

def prior (o : Origin) (r : Registers) (pc : Nat) (p : Plan) (tree : Effects.Tree) :=
  (BranchCalls.taken o r p).map fun yes =>
    tree.observe (CarryBody.compiled o) (BranchCalls.env r pc p) (fun _ => yes)

theorem asSource (o : Origin) (r : Registers) (pc : Nat) (p : Plan) :
    prior o r pc p (BranchCalls.tree p) =
    (BranchCalls.taken o r p).map fun yes =>
      (BranchCalls.tree p).observe false (BranchCalls.env r pc p) (fun _ => yes) := by
  have calls (t : Effects.Tree) (v : Effects.Env) (b : Bool) :
      t.observe (CarryBody.compiled o) v (fun _ => b) = t.observe false v (fun _ => b) := by
    cases o
    · rfl
    · exact (Effects.equivalence t v _).1
  simp only [prior,calls]

theorem sound {pc : Nat} {u : Program} {p : Plan} {r : Registers}
    (o : Origin) (h : plan pc u = some p) (fit : p = .ret → r 30 < 2^64) :
    eval o r pc u = prior o r pc p (BranchCalls.tree p) := by
  rw [asSource]
  have val (x : Relative) :
      (Effects.arg0.pair (fun _ => Body.nextPC pc x.delta)).1 = Body.nextPC pc x.delta :=
    BranchCalls.value _ (Nat.mod_lt _ (by decide))
  have taken (x : Relative) (i : Event) : choose pc x i true =
      [i,branch (Effects.arg0.pair (fun _ => Body.nextPC pc x.delta)).1 128 true] := by
    rw [val,choose,destination]; rfl
  unfold plan at h
  split at h <;> cases h
  · rename_i x d
    simp only [eval,BranchCalls.taken]
    cases Condition.checkFlags o (r 32) d with
    | none => rfl
    | some b => cases b <;> first | rfl | exact congrArg some (taken x _)
  · rename_i x i w z
    simp only [eval,BranchCalls.taken]
    cases ((readX r i w == 0) == z) <;> first | rfl | exact congrArg some (taken x _)
  · rename_i x i b
    simp only [eval,BranchCalls.taken]
    cases (readX r i 32).testBit b <;> first | rfl | exact congrArg some (taken x _)
  · rename_i x
    simp only [eval,destination]
    change some [branch _ 128 false] =
      some [branch (Effects.arg0.pair (fun _ => Body.nextPC pc x.delta)).1 128 false]
    rw [val]
  · rename_i x
    simp only [eval,destination,addition]
    change some [_,branch _ 129 false] =
      some [(.X_set,[30,64,Body.nextPC pc 4]),
        branch (Effects.arg0.pair (fun _ => Body.nextPC pc x.delta)).1 129 false]
    rw [val]
  · simp only [eval,readX,show (30:Nat) ≠ 31 by decide,if_false,Nat.mod_eq_of_lt (fit rfl)]
    rfl

#print axioms addition
#print axioms destination
#print axioms asSource
#print axioms sound
end NiuePay.BranchOperands
