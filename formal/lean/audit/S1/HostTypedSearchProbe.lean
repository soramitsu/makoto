import HostTypedSearchControls

/-! No hand-written hints, witnesses, plans or weights are inputs.
    A third program changes a callee coefficient to nine. Replay the
    new evidence on that stream and reject stale evidence. -/
open Makoto.S1 Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups
open Ranked.LexRank Ranked.LexRank.Symbolic Guarded Guarded.Weighted
open Discovery
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("weighted search " ++ msg))

private def wide : Schema.Program :=
  let sum := Addition.plus (Addition.plus (Sample.times "9" Fixture.x) Fixture.y) Sample.z
  let cs := (Sample.later "0").take 4 ++ [Transfer.le (Fixture.lit "0") sum]
  {Sample.original with specFns := [Sample.forward,{Sample.backward "0" with requires := cs}]}

private def countCuts (z : Proposal) : Nat × Nat :=
  let arms := z.certificate.bodies.map fun (d : Derivation) =>
    d.bound.length + d.base.length + d.successor.length
  (arms.sum,(z.certificate.claims.map List.length).sum)

private def solve (bs : List UInt8) (limit claims cuts : Nat) : IO (List UInt8) := do
  let some bytes := Wire.produce bs 16 limit | fail "no proposal"
  let some z := Wire.parse bytes | fail "wire parse"
  unless Wire.serialize z == bytes && countCuts z == (cuts,cuts) do fail "evidence shape"
  let some (_,t) := Wire.check bs 64 16 bytes | fail "proof rejection"
  unless (published t).length == claims && (extra t).isEmpty do fail "coverage"
  if (Wire.check (bs ++ [0]) 64 16 bytes).isSome || (Wire.check bs 64 0 bytes).isSome ||
      (Wire.produce (bs ++ [0]) 16 limit).isSome || (Wire.produce bs 0 limit).isSome then
    fail "malformed input or zero fuel"
  return bytes

private def reject (bs bytes : List UInt8) (msg : String) : IO Unit := do
  if (Wire.check bs 64 16 bytes).isSome then fail msg

private def lowLimit (bs : List UInt8) (limit : Nat) : IO Unit := do
  let some smaller := Wire.produce bs 16 limit | fail "proposal expected"
  reject bs smaller "incomplete proposals cannot authorize replay"

private def malformed (bs bytes : List UInt8) : IO Unit := do
  for k in List.range bytes.length do
    if (Wire.parse (bytes.take k)).isSome then fail "accepted proper prefix"
  let overlong := [130,0] ++ bytes.tail
  let some (_,[]) := Wire.proposal.read overlong | fail "noncanonical control"
  for bad in [overlong,bytes ++ [0],bytes ++ bytes,List.replicate 70 255 ++ [1]] do
    if (Wire.parse bad).isSome then fail "malformed data"
    reject bs bad "malformed evidence"
  let some z := Wire.parse bytes | fail "mutations"
  let c := z.certificate
  for changed in [{z with scheme := []},{z with hints := []},
      {z with hints := [⟨0,[1,1,1]⟩,⟨0,[1,1,1]⟩]},
      {z with witnesses := [[0,0,-1],[0,0,0]]},
      {z with certificate := {c with bodies := c.bodies.reverse}},
      {z with certificate := {c with claims := c.claims.reverse}},
      {z with certificate := {c with claims := c.claims.drop 1}}] do
    let payload := Wire.serialize changed
    unless (Wire.parse payload).isSome do fail "syntactically valid control"
    reject bs payload "semantically invalid evidence"

/-! Multiplication vanishes at every probe in the interpolation grid
    but changes the result at (1,1,0). The searcher still proposes the
    original coefficients. They cannot justify the changed declaration. -/
private def deceptive (old : List UInt8) : IO Unit := do
  let product := Fixture.number (.Binary .Mul Fixture.x Fixture.y)
  let g := {Sample.forward with body := Addition.plus Sample.forward.body product}
  let p := {Sample.original with specFns := [g,Sample.backward "0"]}
  let bs := Calls.Series.Demo.bytes p
  let some (_,t,[]) := HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.inspect bs Addition.ranks 64 | fail "nonlinear generation"
  unless (published t).length == 15 && Search.point p 16 0 [1,1,0] == some 3 do fail "changed answer"
  let some bytes := Wire.produce bs 16 4 | fail "misleading samples"
  let some z := Wire.parse bytes | fail "nonlinear proposal"
  unless z.hints == Sample.hints do fail "interpolation"
  reject bs bytes "trusted sampled law"
  reject bs old "stale affine law"

private def pivots : IO Unit := do
  let some [first] := Search.decompose [⟨-1,[1]⟩,⟨0,[1]⟩] 1 1 ⟨-1,[1]⟩ | fail "backtracking"
  unless first.index == 0 do fail "wrong row"
  let wideInt := (2 : Int)^521 + 734
  for n in [0,1,-1,63,-64,64,-65,wideInt,-wideInt] do
    unless Wire.integer.read (Wire.integer.write n ++ [41]) == some (n,[41]) do fail "integer transport"

def main : IO Unit := do
  pivots
  let wideBytes := Calls.Series.Demo.bytes wide
  let weightedBytes ← solve Sample.core 4 15 3
  let guardedBytes ← solve Transfer.core 0 11 0
  let wideProof ← solve wideBytes 9 15 3
  unless weightedBytes != wideProof do fail "unchanged multipliers"
  deceptive weightedBytes
  malformed Sample.core weightedBytes
  lowLimit Sample.core 3
  lowLimit wideBytes 8
  reject Sample.core guardedBytes "wrong source"
  reject Transfer.core weightedBytes "wrong obligations"
  reject wideBytes weightedBytes "stale multiplier"
  for (p,bytes) in [(Sample.program "2",weightedBytes),(Transfer.source "2",guardedBytes)] do
    let bs := Calls.Series.Demo.bytes p
    if (Wire.produce bs 16 16).isSome then fail "inadmissible sampling"
    reject bs bytes "false call domain"
  IO.println "Generated and independently replayed 15, 11 and 15 claims at pivot bounds 4, 0 and 9. Rejected stale, malformed, incomplete and false evidence."
