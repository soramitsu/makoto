import HostTypedExposedOrder

/-! Check the decoded projections at all five coercions. Reverse the
    comparison and remove a field from the source object. -/
open Makoto.S1 Raw.Full Raw.Full.Goal WindowsMeaning WindowsMeaning.Refinements EchoLock Schema
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("exposed clause " ++ why))

private def projection (result : Bool) (e : Spec) : Option Nat :=
  match e with
  | ⟨.Lift ⟨.Field ⟨.Local 0,.Refined 2,_⟩ k,_,_⟩,.MathInt,_⟩ =>
    if result then none else some k
  | ⟨.Lift ⟨.Field ⟨.Result,.Refined 2,_⟩ k,_,_⟩,.MathInt,_⟩ =>
    if result then some k else none
  | _ => none

private def run (v : Raw.Full.Value) (result : Bool) (e : Spec) : Option Bool := do
  let ⟨.Binary .Le a b,.Bool,_⟩ := e | none
  let x ← StatsConstructor.fieldAt v (← projection result a)
  let y ← StatsConstructor.fieldAt v (← projection result b)
  return decide (x ≤ y)

private def check (c : Clause) : IO Unit := do
  let result := StatsConstructor.resultOrder layout 2 c.prop
  let e := Exposed.expression c.prop
  let ⟨.Binary .Le a b,.Bool,_⟩ := c.prop | fail "shape"
  let reversed := {c.prop with kind := .Binary .Le b a}
  unless ordinary e && projection result (Exposed.operand a) == some 1 &&
      projection result (Exposed.operand b) == some 0 &&
      !(StatsConstructor.resultOrder layout 2 reversed || Package.Counter.invariant layout 2 reversed) do
    fail "field order"
  let .node k (v::_) := stats 3 2 | fail "record"
  unless (run (.node k [v]) result e).isNone do fail "short value"
  for (x,y) in [(3,2),(3,3),(3,4)] do
    let value := stats x y
    let original := if result then StatsConstructor.satisfied value c else localRead value c.prop
    let expect := some (decide (y ≤ x))
    unless run value result e == expect && original == expect &&
        run value result (Exposed.expression reversed) == some (decide (x ≤ y)) do
      fail "ordering"

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut bodies := 0
  let mut visible := 0
  let mut special := 0
  for name in ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
      "pair","search","tls","transfer","workspace"] do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let some p := WindowsMeaning.Refinements.check bs (if name == "echo" then [10] else []) | fail name
    unless p.package == name do fail "package name"
    for f in p.fns do
      if f.body.isSome then
        bodies := bodies + 1
        for c in f.requires ++ f.ensures do
          unless ordinary (Exposed.expression c.prop) do fail "remaining coercion"
          if ordinary c.prop then visible := visible + 1
          else
            check c
            special := special + 1
  unless bodies == 74 && visible == 80 && special == 5 do fail "coverage"
  IO.println "Checked 85 clauses across 74 bodies, 15 field comparisons, 5 reversals and 5 short values."
