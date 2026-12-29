import HostFlowSequence
import HostWindowRows
import HostPrefixWindow
import HostReadyInputs

/-! Separate the unchanged released wrapper from longer test programs
    that keep only its result range clause. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def observe : Machine.Obs := fun _ _ => List.replicate 96 31

private def tape (n : Nat) (status : Int) : Machine.Tape observe := fun i a =>
  let r : Host.Reply := ⟨if i+1 = n then status else -2,List.replicate 96 31⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial

private def trial (p : Program) (f : Func) (n : Nat) (z : Int) : IO Unit := do
  let out : Host.Bytes := List.replicate 97 7
  let values := HostPrefix.values [8] [1,2,3,4] [9] out
  let some s := Calls.prepare p f values | failCase "arguments"
  let some c := Raw.beginAt machine p 7 | failCase "entry"
  let run := fun (steps fuel : Nat) =>
    let b : Raw.Budget := ⟨steps,1⟩
    let m := Calls.boot f 7 s b
    drive machine (Machine.engine observe) p f b fuel c ⟨m,Effects.World.finite [],tape n z⟩
  let len := n+1
  let fuel := 10*len+4
  let .success ans := run len fuel | failCase "sequence failed"
  unless ans.value == number z .I64 && ans.state.ticks == len &&
      ans.memory.calls.live.store.locals ==
        (HostPrefix.written [8] [1,2,3,4] [9] (List.replicate 96 31 ++ [7]) z).locals do
    failCase "wrong result or store"
  for (steps,gas) in [(len,0),(len,n),(0,fuel),(n,fuel)] do
    let .rejected .limit _ _ := run steps gas | failCase "expected a limit"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let raw := (← IO.FS.readBinFile path).data.toList
  unless Sequence.verifyBytes raw 7 WindowRows.prefixLayout do failCase "byte check failed"
  if Sequence.verifyBytes (raw ++ [10]) 7 WindowRows.prefixLayout then failCase "canonical bytes"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing sign_prefix"
  let some [call,ret] := f.body | failCase "wrong body"
  let some (_,rows) := Sequence.questions p 7 | failCase "release"
  unless rows.length == 8 && rows.all (WindowRows.accepts WindowRows.prefixLayout) do
    failCase "unproved original questions"
  for n in [2,3,8,16] do
    let calls := (List.range n).map fun i => {call with site := i}
    let body := calls ++ [{ret with site := n}]
    let changed := {f with body := some body, ensures := f.ensures.take 1}
    let q := {p with fns := p.fns.set 7 changed}
    let some (code,gs) := Sequence.questions q 7 | failCase s!"test program {n}"
    let base := 5*(n-1)
    let layout := {WindowRows.prefixLayout with
      status := WindowRows.signed (4+base), result := WindowRows.signed (8+base)}
    unless code.length == n+1 && gs.length == 1 && Sequence.verify q 7 layout do
      failCase "test range clause"
    let some clause := changed.ensures.head? | failCase "missing status clause"
    let badClause := {clause with prop := {clause.prop with kind := .Bool false}}
    let wrong := {q with fns := q.fns.set 7 {changed with ensures := [badClause]}}
    if (Sequence.questions wrong 7).isNone || Sequence.verify wrong 7 layout ||
        Sequence.verify q 7 {layout with result := WindowRows.signed 8} then
      failCase "false clause or stale alias"
    let stale := {ret with kind := .Return (some (.Copy 3))}
    let .Call dst _ xs [] := call.kind | failCase "expected a call"
    let edit := fun a => {call with kind := .Call dst (.Fn 10) a []}
    for other in [calls,ret::body,calls ++ [stale],
        body.set 1 (edit (xs.take 5)),body.set 1 (edit (xs.set 5 (.Mut ⟨0,[]⟩)))] do
      let r := {q with fns := q.fns.set 7 {changed with body := some other}}
      if (Sequence.questions r 7).isSome then failCase "accepted changed instructions"
    for z in [96,-4095,-1] do trial q changed n z
  IO.println "crypto release 8 rows, test sequences 2/3/8/16 calls, 12 returns, 48 limits, 29 rejections"
