import EchoRecordTable
import EchoRecordSchedule

open Makoto.S1 Schema Raw Full Goal Goal.Package EchoLock.Record
set_option autoImplicit false
set_option maxRecDepth 10000

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def limit64 : Int := 18446744073709551615

private def rows : List Counter.Row :=
  [⟨16,2,3,5,9,5,5⟩,⟨16,4,5,7,2,12,7⟩,
   ⟨16,6,7,limit64,limit64,limit64,limit64⟩,⟨16,8,9,1,1,limit64,limit64⟩]

private def planFor (expected : List Counter.Row) : Table :=
  [(15,.construct),(16,.record),(18,.test expected)]

private def budget : Budget := ⟨1024,4⟩

def main (args : List String) : IO Unit := do
  let [file] := args | failureAt "expected echo.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bytes | failureAt "noncanonical Core"
  unless checkBytes bytes && verifyLock bytes do failureAt "lock proof does not cover this Core"
  let some callback := p.fns[13]? | failureAt "missing callback"
  let some code := callback.body | failureAt "missing callback code"
  let some first := code[0]? | failureAt "missing callee"
  let changed := {callback with body := some (code.set 0 {first with kind := .Return none})}
  if recognized {p with fns := p.fns.set 13 changed} || checkBytes [] then
    failureAt "accepted an altered lock wrapper"
  let sample := [0,1,limit64-1,limit64]
  for r in sample do
    for s in sample do
      for x in sample do
        for y in sample do
          let q : EchoLock.Request := ⟨4,word x,word y⟩
          let .ok (after,ret) := EchoLock.run p ⟨26,2⟩ 26 q (EchoLock.stats r s)
            | failureAt "callback exceeded proved bounds"
          let received := min limit64 (r+x)
          unless after == EchoLock.stats received (min received (s+y)) && ret == Full.unit do
            failureAt "wrong callback value"
  let some (stmt,_) := EchoLock.locate p | failureAt "missing mutex site"
  unless EchoLock.site stmt && !EchoLock.site {stmt with site := 46} do
    failureAt "site check lost"
  let table := planFor rows
  unless verify bytes table 18 budget 2048 do failureAt "counter table did not verify"
  let some f := p.fns[18]? | failureAt "new entry"
  let some g := p.fns[16]? | failureAt "new record"
  let some c := p.fns[15]? | failureAt "new constructor"
  let some xs := f.body | failureAt "empty test"
  let some first := rows[0]? | failureAt "missing test row"
  let some step := xs[2]? | failureAt "missing call"
  let some assertion := xs[3]? | failureAt "missing assertion"
  let some later := xs[5]? | failureAt "missing later assertion"
  let setFn := fun i h => {p with fns := p.fns.set i h}
  let altered := fun ys => setFn 18 {f with body := some ys}
  let bodies := [setFn 15 {c with body := none},setFn 16 {g with body := some []},
    setFn 16 {g with ensures := g.ensures.drop 1},setFn 16 {g with requires := []},
    setFn 16 {g with params := g.params.reverse},setFn 18 {f with mayDiverge := true},
    altered (xs.set 2 {step with site := 21}),altered (xs.set 3 {assertion with kind := later.kind}),
    altered (xs.eraseIdx 3),altered (xs.take 10)]
  for q in bodies do
    if checked q table then failureAt "accepted changed function"
  let tables := [table.drop 1,table.eraseIdx 1,table ++ table,planFor rows.reverse,
    planFor (rows.take 3),planFor (rows.set 0 {first with high := 6}),
    planFor (rows.set 0 {first with sent := 0}),planFor (rows.set 0 {first with index := 15}),
    planFor (rows.set 0 {first with assertSite := 4})]
  for bad in tables do
    if checked p bad then failureAt "accepted changed roles or inventory"
  for (b,n) in [(⟨1,4⟩,2048),(⟨1024,1⟩,2048),(budget,1)] do
    let .rejected .limit _ _ := Calls.enter p 18 [] b n | failureAt "execution bound lost"
  if verify [] table 18 budget 2048 then failureAt "accepted empty bytes"
  IO.println "echo: 256 bounded callback executions, 3 wrapper and site refusals OK"
  IO.println "echo: 3 closed bodies, 4 exclusive updates, 10 body, 9 table and 4 execution or byte refusals OK"
