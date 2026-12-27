import EchoClosure
import HostReadyInputs

/-! Exercise the worker's checked operand transfer against the release. -/
open Makoto.S1 Schema SharedCells HostLive
open HostLive.Samples (failCase)
set_option autoImplicit false

private def edited (p : Schema.Program) (i : Nat) (f : Func) : Schema.Program :=
  {p with fns := p.fns.set i f}

private def sample (args : List Arg) : Bool := Id.run do
  let m : Handle := ⟨7,.mutex,2⟩
  let a : Handle := ⟨18,.atomic,30⟩
  let q := EchoShared.child m a (-9) 4512
  let some (child,saved) := Closure.relay q args | return false
  let some cleaned := Closure.dispose q (Closure.plan EchoClosure.types) | return false
  unless (operand q (.copy 1)).isNone && (operand q (.copy 2)).isNone &&
      (Closure.relay saved args).isNone && (dropPlace saved ⟨1,[]⟩).isNone &&
      (dropPlace saved ⟨2,[]⟩).isNone do return false
  for i in [:5] do
    unless samePayload (child i) (q i) && samePayload (saved i) (cleaned i) &&
      samePayload (saved i) (EchoClosure.residue (-9) 4512 i) do return false
  return true

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let some p := EchoLock.decode (← IO.FS.readBinFile path).data.toList | failCase "canonical Core"
  let some f := p.fns[14]? | failCase "worker"
  let some g := p.fns[7]? | failCase "service"
  let some [⟨.Call none (.Fn 7) args [],0,x⟩,last] := f.body | failCase "worker call"
  let some d := g.locals[1]? | failCase "service local"
  unless p.package == "echo" && f.name.modName == "main" && f.name.name == "main::{closure#0}" &&
      g.name.modName == "main" && g.name.name == "serve_connection" &&
      EchoClosure.check p && sample args do
    failCase "worker handoff"
  let typed := fun q => Closure.accepts q 14 7 EchoClosure.types
  let body := fun xs => edited p 14 {f with body := some xs}
  let argument := fun ys => body (EchoClosure.callBody ys x last.span)
  let action := fun k => body [⟨k,0,x⟩,last]
  let declaration := fun t => edited p 7 {g with locals := g.locals.set 1 t}
  let invalid := [
    argument (args.set 1 (.Value (.Copy 1))), argument (args.set 2 (.Value (.Copy 2))),
    argument (args.set 0 (.Value (.Move 0))), argument (args.set 3 (.Value (.Move 3))),
    argument (args.set 2 (.Value (.Move 1))),
    argument ((args.set 1 (.Value (.Move 2))).set 2 (.Value (.Move 1))),
    argument (args.take 3), argument (args ++ [.Value (.Move 1)]),
    argument (args.set 1 (.Shared ⟨1,[]⟩)),
    action (.Call none (.Fn 14) args []), action (.Call (some 1) (.Fn 7) args []),
    action (.Drop ⟨1,[]⟩), body [⟨.Call none (.Fn 7) args [],0,x⟩],
    body [⟨.Call none (.Fn 7) args [],0,x⟩,⟨.Drop ⟨1,[]⟩,1,x⟩,last],
    edited p 7 {g with params := g.params.set 1 ⟨1,.Ref⟩},
    edited p 7 {g with params := g.params.set 1 ⟨2,.Value⟩},
    edited p 7 {g with body := none}, edited p 7 {g with ret := .Int .I64},
    edited p 14 {f with effects := [.Thread]}, edited p 14 {f with locals := f.locals ++ [d]},
    declaration {d with ty := .Shared (.Mutex (.Refined 3))},
    declaration {d with ghost := true}, declaration {d with isMutable := true}]
  for (bad,i) in invalid.zipIdx do
    if typed bad then failCase s!"accepted invalid worker case {i}"
  let missing := edited p 7 {g with body := some [last]}
  unless typed missing && !EchoClosure.check missing do failCase "service cleanup refused"
  IO.println s!"Echo 14 -> 7, 2 copies and 2 moves, {invalid.length} relay rejections, 1 missing cleanup rejected"
