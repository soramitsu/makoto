import HostTypedGroupCycle

/-! Exercise the byte checker on a longer cycle and an independent
    caller. The counts and the ordering hints are not certificates of
    the published statements. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ranked.LexRank Ranked.LexRank.Fixture Ranked.LexRank.Groups.Demo
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("mutual descent " ++ msg))

private def relay (k : Nat) : Schema.SpecFn :=
  {second with name := ⟨"main","relay" ++ toString k⟩
               body := Fixture.number (.Call (k+2) [x,y,z])}

private def above : Schema.SpecFn :=
  {first with name := ⟨"main","outside"⟩,recursive := false,decreases := [],body := call x y}

private def ring (n : Nat) : Schema.Program :=
  {table "1" with specFns := first :: ((List.range n).map relay ++ [second,above])}

private def ranks (n : Nat) : Groups.Scheme :=
  ⟨0,[0,1],n+1⟩ :: ((List.range n).map (fun k => ⟨0,[1,0],n-k⟩) ++
    [⟨0,[1,0],0⟩,⟨1,[],0⟩])

private def validate (p : Schema.Program) (u : Groups.Scheme) : IO Unit := do
  let bs := Calls.Series.Demo.bytes p
  let some (q,t,[]) := Generated.Groups.inspect bs u 64 | fail "inspection"
  unless q.package == "nested" && q.specFns.length == u.length &&
      (published t).length == 2 && (extra t).isEmpty do fail "coverage"
  if (Generated.Groups.inspect bs u 0).isSome ||
      (Generated.Groups.inspect (bs ++ [0]) u 64).isSome then fail "binder or byte limit"

private def refuse (p : Schema.Program) (u : Groups.Scheme) : IO Unit := do
  let bs := Calls.Series.Demo.bytes p
  let some q := decodeAll bs | fail "negative decode"
  unless (generate q).isSome do fail "negative generation"
  if Groups.check q u || (Generated.Groups.check bs u).isSome then fail "bad cycle"

def main : IO Unit := do
  validate (table "1") Groups.Demo.policy
  validate (table "0") Groups.Demo.policy
  validate (ring 4) (ranks 4)
  refuse cycle Groups.Demo.policy
  refuse (ring 4) ((ranks 4).set 2 ⟨0,[1,0],4⟩)
  refuse (ring 4) ((ranks 4).set 6 ⟨0,[],0⟩)
  refuse (table "1") [⟨0,[0,1],0⟩,⟨0,[1,0],0⟩]
  refuse (table "1") [⟨0,[0,1],1⟩,⟨0,[0,1],0⟩]
  refuse (table "1") [⟨0,[0,1],1⟩,⟨0,[1,99],0⟩]
  refuse (table "1") (Groups.Demo.policy.dropLast)
  refuse (table "1") (Groups.Demo.policy ++ [⟨1,[],0⟩])
  let p := table "1"
  let bad := {answer 1 with hyps := [.app 9 .nil]}
  let seq := {answer 1 with binders := [⟨0,.Seq .MathInt,.version 0 0⟩]}
  if Generated.Groups.confined p (.obligation bad) ||
      Generated.Groups.confined p (.example (.app 9 .nil)) ||
      Generated.Groups.available p 64 seq.binders then fail "unchecked contexts"
  IO.println "Checked two and six mutually recursive declarations. Refused eight cycle or ordering edits and nine input or scope controls."
