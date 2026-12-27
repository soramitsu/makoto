import HostCryptoExamples
import HostReadyInputs

/-! Flip each polarity, exchange outcomes, and change actual byte
    literals. For the slice edits, require the same question count. -/
open Makoto.S1 Schema Raw Full Goal ExampleGoals HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def inventory (p : Schema.Program) : IO Unit := do
  let some groups := p.examples.mapM (transcript p) | failCase "missing transcript"
  unless groups.map List.length == [2,2,2,2,3,3] && groups.flatten.length == 14 &&
      groups.flatten.all (fun r => decide (r.1 = .example)) do failCase "declaration inventory"
  unless VectorRows.verify p && SignRows.verify p do failCase "body certificate"

private def reject (p : Schema.Program) (es : List Schema.Example) : IO Unit := do
  let q := {p with examples := es}
  inventory q
  if CryptoExamples.check q || CryptoExamples.verify q then failCase "changed examples"

private def changedArray (x : Spec) (s : String) : IO Spec := do
  let .Array [b] := x.kind | failCase "sentinel"
  return {x with kind := .Array [{b with kind := .Int s}]}

private def arguments (p : Schema.Program) (i : Nat) (x : Schema.Example) : IO Unit := do
  let [a,b,c,d] := x.args | failCase "slice inputs"
  let some out := d.after | failCase "slice output"
  let other ← changedArray out "8"
  let .Array [u,v,_] := b.before.kind | failCase "message"
  let few := {b.before with kind := .Array [u,v],ty := .Array (.Int .U8) 2}
  let smaller := {out with kind := .Array [],ty := .Array (.Int .U8) 0}
  let changes := [[a,{b with before := few},c,d],
    [a,b,c,{d with after := some other}],
    [a,b,c,{d with before := other,after := some other}],
    [a,b,c,{d with after := some smaller}]]
  for args in changes do
    reject p (p.examples.set i {x with args})

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless CryptoExamples.verifyBytes bs do failCase "combined Crypto certificate"
  let some p := WindowRows.decode bs | failCase "Crypto decode"
  inventory p
  for (x,i) in p.examples.zipIdx do
    let some other := p.examples[if i % 2 == 0 then i + 1 else i - 1]? | failCase "example pair"
    reject p (p.examples.set i {x with positive := !x.positive})
    reject p (p.examples.set i {x with outcome := other.outcome})
    if i < 4 then
      unless Scalar.check p x do failCase "scalar declaration"
    else
      if Scalar.check p x then failCase "unhandled slice scalar"
      let some lit := x.outcome | failCase "slice outcome"
      let valid := {x with outcome := some {lit with kind := .Int (if x.positive then "-1" else "95")}}
      reject p (p.examples.set i valid)
      arguments p i x
  let a::b::tail := p.examples | failCase "first pair"
  reject p (b::a::tail)
  if CryptoExamples.check {p with examples := tail} then failCase "missing examples"
  IO.println "Crypto 26 body and 14 declaration questions, 6 polarities, 8 outcomes, 8 slice edits, order and count"
