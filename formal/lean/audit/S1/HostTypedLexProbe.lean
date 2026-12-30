import HostTypedLexEmpty

/-! Use decoded synthetic programs, without any publication identity.
    Selecting a model and proving the generated claims remain distinct. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ranked.LexRank.Fixture
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("tuple descent " ++ msg))

private def triple (order : List Schema.Spec) : Schema.Program :=
  let z := number (.Local 2)
  let again := fun a b c => number (.Call 0 [a,b,c])
  let fresh : Schema.SpecFn := {spec "1" with
    params := [0,1,2], locals := (spec "1").locals ++ [⟨.Source "z" 0,.MathInt,false,false,sp⟩]
    decreases := order
    body := number (.If (gt x) (number (.If (gt y)
      (number (.If (gt z) (again x y (sub z "1")) (again x (sub y "1") x)))
      (again (sub x "1") y y))) z)}
  let post := test (.Binary .Eq (again (lit "1") (lit "1") (lit "1")) (lit "0"))
  {fixture "0" with specFns := [fresh],fns := [{entry "0" with ensures := [⟨post,.SpecFile,sp⟩]}]}

private def validate (p : Schema.Program) : IO Unit := do
  let bs := Calls.Series.Demo.bytes p
  let some (q,t,[]) := Generated.Lexicographic.check bs 12 | fail "missing acceptance"
  unless q.package == "nested" && (published t).length == 4 && (extra t).isEmpty &&
      (Generated.check bs).isNone do fail "unexpected goal route"
  if (Generated.Lexicographic.check bs 0).isSome ||
      (Generated.Lexicographic.check (bs ++ [0]) 12).isSome then fail "bad bound or trailing data"

private def reject (p : Schema.Program) : IO Unit := do
  let bs := Calls.Series.Demo.bytes p
  let some q := decodeAll bs | fail "mutation did not decode"
  unless (generate q).isSome do fail "mutation did not generate"
  if Ranked.LexRank.check q 12 || (Generated.Lexicographic.check bs 12).isSome then
    fail "accepted changed descent"

def main : IO Unit := do
  let z := number (.Local 2)
  validate (fixture "1")
  validate (fixture "0")
  validate (triple [x,y,z])
  reject (fixture "1" "0")
  reject impossible
  reject (triple [x,y])
  reject (triple [x,z,y])
  reject (triple [z,y,x])
  IO.println "Checked nested and three-component descent. Refused five changed ranks or equations and six input controls."
