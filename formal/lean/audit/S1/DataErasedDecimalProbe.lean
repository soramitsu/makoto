import DataErasedDecimalVerify

open Makoto.S1 Schema Raw Full Goal
open Erased.Decimal
set_option autoImplicit false

private def failure {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def execute (p : Schema.Program) (x : Int) : IO Unit := do
  let count := (width x).toNat
  let ticks := count*8
  let fuel := count*12-2
  let .success out := Full.enter p 15 (args x) ⟨ticks,1⟩ fuel | failure "missing return"
  unless out.value == number count .Usize && out.state.ticks == ticks && out.history.length == fuel do
    failure "digit width or trace"
  for (b,n) in [((⟨ticks-1,1⟩ : Budget),fuel),(⟨ticks,0⟩,fuel),(⟨ticks,1⟩,fuel-1)] do
    let .rejected .limit _ _ := Full.enter p 15 (args x) b n | failure "missing resource limit"

private def changed (text : String) (a b : String) (checkRun : Bool := false) : IO Unit := do
  let bad := text.replace a b
  if bad == text then failure "absent target"
  let bytes := bad.toUTF8.data.toList
  let some p := Erased.read bytes | failure "noncanonical edit"
  if (verify bytes 15 64).isSome then failure "accepted edit"
  if checkRun then
    let .success out := Full.enter p 15 (args 100) ⟨500,1⟩ 500 | failure "missing changed return"
    unless out.value == number 2 .Usize do failure "expected a changed digit count"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failure "missing amount Core"
  let data ← IO.FS.readBinFile path
  let bs := data.data.toList
  let some (p,f,_) := verify bs 15 64 | failure "digit_count"
  let some gs := Erased.goals p f 64 | failure "missing obligations"
  unless gs.length == 17 && (gs.filter fun g => decide (g.cls = .lemmaLaw)).length == 6 do
    failure "coverage"
  for g in gs do
    if accepts { g with claim := .prop false } then failure "accepted false goal"
  for bad in [{f with requires := []},{f with ensures := []},{f with ret := .Int .U128}] do
    if matchesEntry p bad then failure "changed contract"
  let some spec := p.specFns[8]? | failure "missing width"
  if checks {p with specFns := p.specFns.set 8 {spec with recursive := false}} then
    failure "changed recursion"
  for x in [0,9,10,100,limit] do execute p x
  let some text := String.fromUTF8? data | failure "encoding"
  changed text "\"lemma\":16" "\"lemma\":17"
  changed text (toString limit) (toString (limit+1))
  changed text "\"Int\":\"10\"" "\"Int\":\"11\""
  changed text "\"U128\",\"value\":\"10\"" "\"U128\",\"value\":\"11\"" true
  IO.println "17 digit goals proved, 5 returns, 15 limits, 17 false goals and 8 changed inputs rejected"
