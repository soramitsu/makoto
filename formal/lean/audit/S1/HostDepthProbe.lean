import HostDepthGate

/-! Exercise the bound separately from bundle validation, including
    paths that a concrete invocation might never select. -/
open Makoto.S1 Schema Raw.Full GateRaw
set_option autoImplicit false

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless Bundle.Depth.verify bytes do failCheck "unverified release"
  let some p := Release.decode bytes | failCheck "bad Core"
  let some f := p.fns[5]? | failCheck "no draw"
  let some h := p.fns[6]? | failCheck "no main"
  let some g := p.fns[8]? | failCheck "no predicate"
  let some rand := p.fns[9]? | failCheck "no random source"
  let some draw := f.body | failCheck "no draw body"
  let some mainBlock := h.body | failCheck "no entry body"
  if Raw.Ceiling.scan p 64 0 draw || Raw.Ceiling.scan p 64 1 mainBlock then
    failCheck "underestimated released call depth"
  let call : Stmt := ⟨.Call none (.Fn 8) [] [],0,f.span⟩
  let lock : Stmt := {call with kind := .WithLock none ⟨0,[]⟩ 8 []}
  let x : Schema.Operand := .Copy 0
  for k in [StmtKind.If x [call] [],.If x [] [call],.While [call] x [] [] [] false,
      .While [] x [] [] [call] false,.Switch x [⟨.None,[]⟩,⟨.Wildcard,[call]⟩],lock.kind] do
    let xs := [{call with kind := k}]
    unless Raw.Ceiling.scan p 64 1 xs && !Raw.Ceiling.scan p 64 0 xs do
      failCheck "ignored nested call"
  let cycle := {g with body := some [call]}
  let read := {rand with
    name := ⟨"@builtin","read_byte"⟩, params := [], ret := Calls.byteType,
    locals := [], ensures := [], effects := [.Io], intrinsic := some .ReadByte}
  unless Calls.byteDecl read do failCheck "bad reader control"
  for q in [{p with fns := p.fns.set 8 cycle},
      {p with fns := p.fns.set 6 {h with params := g.params}},
      {p with fns := p.fns.set 5 {f with params := g.params}},
      {p with fns := p.fns.set 9 {rand with body := some []}},
      {p with fns := p.fns ++ [read]},
      {p with fns := p.fns ++ [{rand with intrinsic := some (.Heap .BoxTryNew)}]}] do
    if Bundle.Depth.checks q then failCheck "bad declaration or recursion accepted"
  if Bundle.Depth.verify (bytes ++ [10]) then failCheck "trailing input accepted"
  IO.println "gate: 4 bodies, 2 examples, depths 2 and 3, 15 negative controls OK"
