import DispatchLink

/-! A constrained-unpredictable throw is outside the instruction
wrapper's catch predicates. Derive this path using the actual decoder
and an abstract successful fetch at the address used in the reset runs.
An ordinary handler call would stop with a distinct helper boundary. -/
namespace NiuePay.TopControl.Pending
open Paths
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def fetch (first second : Nat) : Handler History := fun f args w =>
  if f = "AArch32_MemSingle_read" then
    match args with
    | [4096,2,73,1] => .ok w first 0
    | [4098,2,73,1] => .ok w second 0
    | [4096,4,73,1] => .ok w (first+65536*second) 0
    | _ => .outside .helper
  else script .normal 0 f args w

inductive View where
  | fault (pc enc word : Nat) (see : Int) (e : Fault)
  | boundary (why : Boundary)
  | other
  deriving DecidableEq

def view : Outcome History → View
  | .thrown w e => .fault (w.reg .pc) (w.reg .enc) (w.reg .opcode) w.see e
  | .outside reason => .boundary reason
  | _ => .other

def issued (program : Program) (gen thumb : Bool) (first second : Nat) : View :=
  let ext := connected (fun _ _ _ => .outside .helper) (fetch first second) gen
  let start := initial (if thumb then .thumb else .arm) 4096 true
  view (run program ext 7 .step [] start)

def Witness (thumb : Bool) (first second word : Nat) (tag : Int) (location : String) :=
  Dispatch.decode false (if thumb then "T32" else "A32") word (-1) = (tag,.constrained location) ∧
  issued sail false thumb first second = .fault 4096 (if thumb then 3 else 1) word tag ⟨5,0⟩ ∧
  issued generated true thumb first second = .boundary .pending

end NiuePay.TopControl.Pending
