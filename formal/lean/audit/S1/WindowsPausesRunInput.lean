import WindowsPausesRun
import WindowsPrefixConstruction

/-! Schedule tapes and result checks use returned values, choices and
    elapsed steps. Replacing the unread suffix and saved histories
    leaves both the replay inputs and the leaf check unchanged. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Raw.Full
set_option autoImplicit false

variable (k : Nat) (r : JoinResults) (no : Invocation.Denial)
    (a c d i : Calls.Oracle) (h j l : List Calls.State)

theorem scriptInput :
    script k ⟨Prefix.replace r.worker a h, Prefix.replace r.parent c j⟩
      {no with
        before := {no.before with input := i}
        capture := Stdin.transferInput no.capture i
        out := Prefix.replace no.out d l} =
    script k r no := rfl

theorem observedInput :
    observed k ⟨Prefix.replace r.worker a h, Prefix.replace r.parent c j⟩
      {no with
        before := {no.before with input := i}
        capture := Stdin.transferInput no.capture i
        out := Prefix.replace no.out d l} =
    observed k r no := rfl

#print axioms scriptInput
#print axioms observedInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
