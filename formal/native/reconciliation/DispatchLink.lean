import DispatchProgram
import TopPaths

/-! Link the real selectors, all nineteen scattered decoders and both
exception constructors into the stateful Arm fetch and retry wrappers. -/
namespace NiuePay.TopControl
set_option autoImplicit false
variable {α : Type}

abbrev Execute (α : Type) := String → List Nat → World α → Outcome α

/-- Dispatch supplies the signed SEE register before entering a handler or
throwing. Error_Undefined has the wrapper tag 1. The constrained-unpredictable
constructor has no matching predicate in these wrappers and uses tag 5.
The full source location remains available at Dispatch.decode. -/
def invoke (execute : Execute α) : Resume α Dispatch.Exit :=
  fun _ _ _ event w =>
    match event with
    | .call fn args => execute fn args w
    | .undefined _ => .thrown w ⟨1,0⟩
    | .constrained _ => .thrown w ⟨5,0⟩

def connected (execute : Execute α) (other : Handler α) (c : Bool) :=
  link Dispatch.decode (invoke execute) other c

theorem through_handlers (execute : Execute α) (other : Handler α)
    (depth : Nat) (proc : Proc) (args : List Nat) (w : World α)
    (ok : Covered (run (checked sail) (connected execute other false) depth proc args w)) :
    run generated (connected execute other true) depth proc args w =
      run sail (connected execute other false) depth proc args w :=
  dispatch_correspondence Dispatch.decode Dispatch.decode_eq
    (invoke execute) other depth proc args w ok

theorem a64_attempt (execute : Execute α) (other : Handler α)
    (w u : World α) (word pad fuel : Nat)
    (h : other "Halted" [] w = .ok u 0 pad) :
    run generated (connected execute other true) (fuel+2) .attempt [0,word] w =
      let choice := Dispatch.decode false "A64" word u.see
      asUnit (invoke execute "A64" (u.reg .pc) word choice.2 {u with see := choice.1}) := by
  rw [enter_a64 (connected execute other true) w u word pad fuel h]
  change asUnit (invoke execute "A64" (u.reg .pc) word (Dispatch.decode true "A64" word u.see).2
    {u with see := (Dispatch.decode true "A64" word u.see).1}) = _
  rw [Dispatch.decode_eq]

#print axioms through_handlers
#print axioms a64_attempt
end NiuePay.TopControl
