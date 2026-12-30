import ValidatorBridgeJoinHandles

/-! Emit the ordered initialization states using the original function
    slots and the original Core. The paired Rust test independently
    calls the validator on every outer statement. -/
open Makoto.S1 Schema Raw Raw.Full HostLive ValidatorBridge.Flow
open Joins.Interprocedural.Service
open Lean (Json toJson)
set_option autoImplicit false

private def projection : Schema.Proj → Json
  | .Index i => Json.mkObj [("Index",toJson i)]
  | .Range l r => Json.mkObj [("Range",toJson [l,r])]
  | .Variant i => Json.mkObj [("Variant",toJson i)]
  | .Field i => Json.mkObj [("Field",toJson i)]
  | .Deref => toJson "Deref"

private def pairs {α : Type} [Lean.ToJson α] (xs : List (Schema.Place × α)) := toJson (xs.map fun (p,z) =>
  Json.arr #[Json.mkObj [("local",toJson p.localId),("proj",toJson (p.proj.map projection))],toJson z])


private def outputFields (x : ValidatorBridge.Flow.Init) : Json :=
  Json.arr #[toJson x.whole,toJson x.maybe,pairs x.holes,pairs x.variants,pairs x.lengths]

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)


private def controls (p : Schema.Program) (report : Report) : IO Unit := do
  let some child := p.fns[14]? | fail "missing closure"
  let some [first,last] := child.body | fail "missing forwarding call"
  let args := [Arg.Value (.Copy 0),.Value (.Copy 1),.Value (.Move 2),.Value (.Copy 3)]
  let copy := {first with kind := .Call none (.Fn 7) args []}
  let edit (i : Nat) (f : Func) := {p with fns := p.fns.set i f}
  if (scan p child 256 [copy,last]).isSome then fail "accepted copied mutex"
  if support (edit 14 {child with body := some [copy,last]}) then fail "accepted changed handoff"
  let some worker := p.fns[7]? | fail "missing worker"
  let some body := worker.body | fail "missing service"
  let some drop := body[10]? | fail "missing handle release"
  let duplicate := {worker with body := some (body.set 11 drop)}
  if support (edit 7 duplicate) then fail "accepted duplicate release"
  let some detach := p.fns[36]? | fail "missing task operation"
  if support (edit 36 {detach with intrinsic := some (.Sync .TaskUnpark)}) then fail "wrong detach"
  if (sample p 1 10 resources parentKeys).isSome then fail "accepted exhausted scan"
  let some (some x) := report.child[1]? | fail "missing caller state"
  let unsure := {x with maybe := x.maybe.set 1 true}
  let hole := {x with holes := [(⟨2,[]⟩,true)]}
  if (held unsure 1).isSome || (held hole 2).isSome then fail "accepted ambiguous handle"

def main (paths : List String) : IO Unit := do
  let [file] := paths | fail "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,report) := verify bs 256 | fail "unverified Echo transfers"
  controls p report
  for (i,frames) in [(7,report.worker),(10,report.parent),(14,report.child)] do
    for (frame,j) in frames.zipIdx do
      IO.println (Json.arr #[toJson p.package,toJson i,toJson j,toJson (frame.map outputFields)]).compress
