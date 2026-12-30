import ValidatorBridgeJoinObserved
import ValidatorBridgeJoinBranchCases

/-! Export the initial state and every outer statement exit. A
    separate Rust test traverses the original functions and checks
    all five fields at the same ordered positions. -/
open Makoto.S1 Schema Raw Raw.Full HostLive ValidatorBridge.Flow Joins.Interprocedural
open Lean (Json toJson)
set_option autoImplicit false

-- Keep both endpoints and the original order for vectors, even
-- through a box. A slice has an index ticket but no vector length.
private def lengthControl : Bool :=
  let x : LocalDecl := ⟨.Source "v" 0,.Vec (.Int .U8),false,false,⟨0,0,0⟩⟩
  let f := { (Entry.Cases.fn 1 1 1) with locals :=
    [x,{x with ty := .Box x.ty},{x with ty := .Slice (.Int .U8)}] }
  let p := Entry.Cases.pkg f
  let a : Schema.Place := ⟨0,[]⟩
  let b : Schema.Place := ⟨1,[.Deref]⟩
  let st := { Static.begin f with index :=
    [(.Range 4 5,b,none),(.Index 2,⟨2,[]⟩,none),(.Index 3,a,none)] }
  Observation.lengths p f st == [(a,3),(b,4),(b,5)]

private def flagControl : Bool :=
  let x : LocalDecl := ⟨.Temp 0,.Vec (.Int .U8),false,false,⟨0,0,0⟩⟩
  let f := { (Entry.Cases.fn 1 1 1) with locals :=
    [x,{x with ty := .Int .U8},{x with ty := .Seq (.Int .U8),ghost := true}] }
  let p := Entry.Cases.pkg f
  let st := Static.begin f
  let check := Observation.compatible p f st
  check st &&
    check {st with maybe := [true,true,false]} &&
    !check {st with maybe := [false,false,false]} &&
    !check {st with whole := [true,true,false]} &&
    !check {st with maybe := [true,false]} &&
    !check {st with index := [(.Index 3,⟨0,[]⟩,none)]} &&
    (Observation.ghostBits f [0,1,2] st).whole == [true,false,true] &&
    (Observation.ghostBits f [0,1] st).maybe == [true,false,false]

private def projection : Schema.Proj → Json
  | .Index i => Json.mkObj [("Index",toJson i)]
  | .Range l r => Json.mkObj [("Range",toJson [l,r])]
  | .Variant i => Json.mkObj [("Variant",toJson i)]
  | .Field i => Json.mkObj [("Field",toJson i)]
  | .Deref => toJson "Deref"

private def pairs {α : Type} [Lean.ToJson α] (xs : List (Schema.Place × α)) := toJson (xs.map fun (p,z) =>
  Json.arr #[Json.mkObj [("local",toJson p.localId),("proj",toJson (p.proj.map projection))],toJson z])


private def fields (x : ValidatorBridge.Flow.Init) : Json :=
  Json.arr #[toJson x.whole,toJson x.maybe,pairs x.holes,pairs x.variants,pairs x.lengths]

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (paths : List String) : IO Unit := do
  unless lengthControl do fail "wrong vector endpoints"
  unless flagControl do fail "wrong flag observation"
  for path in paths do
    let some name := (System.FilePath.mk path).fileStem | fail "missing name"
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Goal.Subset.readCore bs | fail s!"invalid input {path}"
    unless p.package == name do fail "wrong package"
    let ids := bodies p
    let slots := if name == "echo" then ids.filter (fun i => ![7,10,14].contains i) else ids
    let ordinary := Ordinary.all p 256
    let scope := if ordinary then Scope.ordinary else Scope.host slots
    let route := if ordinary then Route.ordinary Ordinary.rule else Route.host slots.contains
    unless checked p 256 scope && entries p scope == slots do fail "unchecked calls"
    for i in slots do
      let some f := p.fns[i]? | fail "missing slot"
      let some code := f.body | fail "missing body"
      let some frames := Observation.collect p f route 256 code | fail s!"unmatched state {name} {i}"
      unless frames.length == code.length + 1 do fail "incomplete trace"
      for (frame,j) in frames.zipIdx do
        IO.println (Json.arr #[toJson name,toJson i,toJson j,toJson (frame.map fields)]).compress
