import ValidatorBridgeJoinNestedCases
import ValidatorBridgeJoinSlots

open Makoto.S1 Raw Raw.Full ValidatorBridge.Flow.Joins
open Lean (Json toJson)
open NativeProof.CoreJson
set_option autoImplicit false

private def json : Nat → J → Option Json
  | 0,_ => none
  | n+1,x => do
    match x with
    | .nil => return .null
    | .bool b => return toJson b
    | .nat i => return toJson i
    | .str s => return toJson s
    | .arr xs => return .arr (← xs.mapM (json n)).toArray
    | .obj fields => return .mkObj (← fields.mapM fun (k,v) => do return (k,← json n v))

private def rows : IO Unit := do
  for i in [:6] do
    let some p := json 128 (Schema.encode (Cases.examplePkg i)) |
      throw (IO.userError "cannot encode nested program")
    IO.println (Json.arr #[p,toJson (Cases.verified i)]).compress

private def trial (x : Bool) (fuel : Nat) : Option Nat :=
  match enter (Cases.examplePkg 0) 5 [bit x] ⟨fuel,1⟩ 64 with
  | .success out =>
    match out.value with
    | .node (.bit b) [] => if b = x then some out.state.ticks else none
    | _ => none
  | _ => none

def main (paths : List String) : IO Unit := do
  if paths == ["--rows"] then return ← rows
  for x in [true,false] do
    let some ticks := trial x 64 | throw (IO.userError "failed nested fixture")
    unless trial x ticks == some ticks do throw (IO.userError "wrong step cutoff")
    let .rejected .limit _ _ := enter (Cases.examplePkg 0) 5 [bit x] ⟨ticks-1,1⟩ 64 |
      throw (IO.userError "wrong cutoff fault")
    IO.println s!"nested {x} ticks {ticks}"
  let mut covered := 0
  let mut allBodies := 0
  let mut whole := 0
  for path in paths do
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Goal.Subset.readCore bs | throw (IO.userError s!"invalid source {path}")
    let ids := ((p.fns.zipIdx).filter fun (f,_) => f.body.isSome).map Prod.snd
    let ok := ids.filter fun i => p.fns[i]?.any fun f => functionAt p f 256
    let ordinary := ids.filter fun i => p.fns[i]?.any fun f => Static.function p f
    unless ok == ordinary do throw (IO.userError s!"changed coverage {path}")
    let accepted := acceptsAt p 256
    unless accepted == Static.accepts p do throw (IO.userError "package verdict")
    if accepted then whole := whole + 1
    unless ok.isEmpty do
      unless verify bs ok 256 do throw (IO.userError "failed selected slots")
      if verify bs (p.fns.length::ok) 256 || verify bs ok 0 || verify (bs ++ [10]) ok 256 then
        throw (IO.userError "accepted negative control")
    IO.println s!"{(System.FilePath.mk path).fileName.getD path} bodies {ok.length}/{ids.length} slots {ok}"
    (← IO.getStdout).flush
    covered := covered + ok.length
    allBodies := allBodies + ids.length
  IO.println s!"packages {whole}/{paths.length}, bodies {covered}/{allBodies}"
