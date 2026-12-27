import DataCallCheck

/-! Check console calls for which Calls emits an event and leaves
    the data frame unchanged. Byte-slice printing is outside this rule. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false

def console (p : Schema.Program) (f : Func) (st : Static.St)
    (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec) : Bool :=
  (Calls.printSite p dst i args ghosts).any (Calls.readyOutput f st)

theorem consoleReady {p : Schema.Program} {f : Func} {st : Static.St} {dst : Option Nat}
    {i : Nat} {args : List Arg} {ghosts : List Spec} (ok : console p f st dst i args ghosts = true) :
    ∃ out, Calls.printSite p dst i args ghosts = some out ∧ Calls.readyOutput f st out = true :=
  (Option.any_eq_true ..).mp ok

#print axioms consoleReady
end Makoto.S1.HostLive.StaticFlow
