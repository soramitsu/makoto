import HostQuestionSound
import HostQuestionFixedFacts

/-! Exercise all admitted endpoint calculations. Refuse edits to the
    frame, position of the old buffer, or shape of the writable loan. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def prior : Term := .var (.free 0 byteSlice)
private def finalValue : Term := .var (.free 1 byteSlice)
private def code : Term := .var (.free 2 (.Int .I64))
private def first : Term := .int 3
private def last : Term := .int 8
private def total : Term := .bin .add first last
private def window (a b : Term) := originalFrame prior finalValue code a b
private def target (i : Nat) : Calls.Targets := [(i,some ⟨9,[]⟩)]
private def request (op : HostOp) (args : List Term) (base : List (Option Term))
    (place : Calls.Targets) (frame : Term) :=
  do
    let range ← Status.expected op args finalValue code
    expand op 71 3 args base code place [range,frame]

private def expected (range a b : Term) : List Var × List Term :=
  ([⟨3,byteSlice,.window 71⟩],range ::
    windowTerms prior finalValue code a b (.var (.free 3 byteSlice)))

theorem supported :
    request .Random [prior,last] [some finalValue] (target 0) (window (.int 0) last) =
        some (expected (Fixed.status code 0) (.int 0) last) ∧
    request .EnvGet [first,prior] [some first,some finalValue] (target 1)
        (window (.int 0) (.len finalValue)) = some (expected (.bin .or (Status.failure code) ((Term.int 0).le code)) (.int 0) (.len finalValue)) ∧
    request .ReadAt [code,prior,first,last,.int 0] [some code,some finalValue] (target 1)
        (window first total) = some (expected (.bin .or (Status.failure code) (((Term.int 0).le code).and (code.le last))) first total) ∧
    request .FileStat [code,prior] [some code,some finalValue] (target 1)
        (window (.int 0) (.int 64)) = some (expected (Fixed.status code 64) (.int 0) (.int 64)) := by
  decide

private def rejected : List (Option (List Var × List Term)) :=
  let args := [prior,last]
  let post := [some finalValue]
  let good := window (.int 0) last
  let call := request .Random args post (target 0)
  [call (.prop true),call (window first last),call (window (.int 0) first),
   call (originalFrame finalValue prior code (.int 0) last),
   call (originalFrame prior finalValue first (.int 0) last),
   request .Random [prior] post (target 0) good,
   request .Random args [none] (target 0) good,
   request .Random args post (target 1) good,
   request .Random args post [(0,none)] good,
   request .Random args post [(0,some ⟨9,[.Index 1]⟩)] good,
   request .Random args post (target 0 ++ target 0) good,
   request .Wipe args post (target 0) good,
   request .BlsSign args post (target 0) good,
   expand .Random 71 3 args post code (target 0) [.prop true,good],
   expand .Random 71 3 args post code (target 0) [Fixed.status code 1,good],
   expand .Random 71 3 args post code (target 0) [Fixed.status first 0,good],
   expand .Random 71 3 args post code (target 0) [.prop true],
   expand .Random 71 3 args post code (target 0) [.prop true,good,good]]

theorem controls : rejected.length = 18 ∧ rejected.all Option.isNone = true := by decide

/-- Compare all six fixed-output tuple layouts. Keep the length
    argument alongside the used bytes. -/
theorem fixedTuples :
    Fixed.tuple .X25519Public [prior,finalValue] = some [prior] ∧
    Fixed.tuple .MlKem768Public [prior,finalValue] = some [prior] ∧
    Fixed.tuple .X25519Shared [prior,code,finalValue] = some [prior,code] ∧
    Fixed.tuple .MlKem768Decap [prior,code,finalValue] = some [prior,code] ∧
    Fixed.tuple .Argon2id [prior,last,code,first,last,total,finalValue] =
      some [.part prior (.int 0) last,last,code,first,last,total] ∧
    Fixed.tuple .BlsSign [code,prior,last,first,total,finalValue] =
      some [code,.part prior (.int 0) last,last,first,total] ∧
    Fixed.tuple .BlsSign [prior,finalValue] = none ∧
    Fixed.tuple .Wipe [prior,finalValue] = none := by decide

#print axioms fixedTuples
#print axioms supported
#print axioms controls
end Makoto.S1.Raw.Full.HostQuestions
