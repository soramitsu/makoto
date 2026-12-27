import HostWindowRows
import HostReadyInputs

/-! Replay all eight generated sign_prefix obligations. Each rule
    must use its actual conclusion and all the named hypotheses. -/
open Makoto.S1 Raw Full Goal HostLive HostLive.Samples StaticFlow.WindowRows
set_option autoImplicit false
set_option maxRecDepth 8192

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let raw := (← IO.FS.readBinFile path).data.toList
  unless verifyBytes raw 7 prefixLayout do failCase "byte check failed"
  if verifyBytes (raw ++ [10]) 7 prefixLayout then failCase "accepted noncanonical bytes"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing wrapper"
  let some rows := StaticFlow.Wrapper.questions p 7 | failCase "rejected generation"
  unless p.package == "crypto" && f.name.name == "sign_prefix" && rows.length == 8 do
    failCase "wrong entry"
  let mut misses := 0
  for (g,r) in rows.zip (rules prefixLayout) do
    unless applies g r && accepts prefixLayout g do failCase s!"wrong rule at {misses}"
    if accepts prefixLayout {g with claim := .prop false} then failCase "false conclusion"
    for h in r.premises do
      let less := {g with hyps := g.hyps.filter fun x => decide (x ≠ h)}
      if accepts prefixLayout less then failCase "missing premise"
      misses := misses + 1
  unless verify p 7 prefixLayout do failCase "unverified wrapper"
  for x in [{prefixLayout with old := bytes 1},{prefixLayout with current := bytes 6},
      {prefixLayout with status := signed 8},{prefixLayout with result := signed 4},
      {prefixLayout with written := bytes 5},{prefixLayout with bytes := bytes 5},
      {prefixLayout with width := 95},{prefixLayout with width := 97}] do
    if verify p 7 x then failCase "changed rule inputs"
  for i in [:f.ensures.length] do
    let some c := f.ensures[i]? | failCase "missing clause"
    let changed := {c with prop := {c.prop with kind := .Bool false}}
    let q := {p with fns := p.fns.set 7 {f with ensures := f.ensures.set i changed}}
    let some bad := StaticFlow.Wrapper.questions q 7 | failCase "false clause prevented generation"
    unless bad.any (fun g => !accepts prefixLayout g) && !verify q 7 prefixLayout do
      failCase "accepted a false source postcondition"
  unless misses == 21 && f.ensures.length == 4 do failCase s!"changed coverage {misses}"
  IO.println "crypto 8 valid rows, 21 omitted premises, 8 false claims, 8 layouts, 4 false clauses rejected"
