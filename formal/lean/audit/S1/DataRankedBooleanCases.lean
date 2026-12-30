import DataRankedBooleanPrefix
import DataRankedIntervalCases

/-! Check the forward recurrence, mutually dependent predicates
    and a subsequent ranked caller. These are controls for the
    model construction on raw syntax. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Booleans
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def forward (i : Nat) (d : String) (op : MachineOp) (test data : Spec) : SpecFn :=
  let next : Spec := ⟨.Binary .Add (x 1) (lit d),.MathInt,sp⟩
  let call := Finite.wide (.Call i [Finite.wide (.Local 0),next,x 2])
  let shift := Finite.wide (.Machine .ShlWrap .U64 [call,⟨.Int "8",.Int .U32,sp⟩])
  let join := Finite.wide (.Machine op .U64 [shift,data])
  Endpoints.output "forward" [.Int .U64,.MathInt,.MathInt]
    (Finite.wide (.If test (Finite.wide (.Int "0")) join))

def stop := prop (.Binary .Eq (x 1) (x 2))
def data := Finite.wide (.Local 0)
def one : Program :=
  ⟨"forward",["main"],[],[],[forward 0 "1" .BitOr stop data],[],[],[],none⟩

theorem recognized : Supply.complete Padded.check one plan = true := by cbv

theorem forwardSolved : ∃ M, Follows one M := Padded.modeled recognized

theorem altered :
    (Padded.read 0 (forward 1 "1" .BitOr stop data)).isNone = true ∧
    (Padded.read 0 (forward 0 "0" .BitOr stop data)).isNone = true ∧
    (Padded.read 0 (forward 0 "1" .Shl stop data)).isNone = true ∧
    (Padded.read 0 (forward 0 "1" .BitOr (prop (.Call 0 [])) data)).isNone = true ∧
    (Padded.read 0 (forward 0 "1" .BitOr stop (Finite.wide (.Call 0 [])))).isNone = true := by cbv

def call (i : Nat) := prop (.Call i [])
def body := prop (.Binary .Or (call 1) (call 0))

def table : Program :=
  ⟨"positive",["main"],[],[],[decl "base" [] (prop (.Bool true)),decl "first" [] (call 2),
    decl "second" [] body,decl "later" [] (call 1)],[],[],[],none⟩

def chosen (i : Nat) := i == 1 || i == 2
def later (i : Nat) := i == 3
def ranks : Plan := ⟨fun i => if later i then 1 else 0,fun _ => 0⟩
def accepts := Positive.accepts (fun i => i == 0) chosen

theorem complete : Positive.plan table (fun _ => false) chosen later ranks = true := by cbv

theorem equations : ∃ M, Follows table M := Positive.modeled complete

theorem extendsBase : Positive.cut table 1 chosen later ranks = true := by cbv

theorem refused :
    accepts (prop (.Not (call 1))) = false ∧
    accepts (prop (.If (call 2) (call 1) body)) = false ∧
    accepts (prop (.Let ⟨0,"test",.Bool,none⟩ (call 2) body)) = false ∧
    accepts (prop (.Call 1 [call 2])) = false ∧
    accepts (Finite.wide (.Call 2 [])) = false ∧
    accepts (prop (.Binary .And (call 2) (call 4))) = false ∧
    Positive.plan table chosen chosen later ranks = false ∧
    Positive.plan table (fun _ => false) chosen (fun _ => false) ranks = false ∧
    Positive.cut table 2 chosen later ranks = false := by cbv

#print axioms recognized
#print axioms forwardSolved
#print axioms altered
#print axioms complete
#print axioms equations
#print axioms extendsBase
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Booleans
