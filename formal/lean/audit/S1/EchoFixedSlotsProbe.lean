import EchoFixedBytes
import HostReadyInputs

/-! Exercise the handle footprint of the actual released service. -/
open Makoto.S1 Schema Raw Full HostLive.FixedSlots
open HostLive.Samples (program failCase)
set_option autoImplicit false

/-- Exercise the projected activation with chosen Raw advice, resuming at
    the saved continuation of each nested call without executing the child. -/
private def traceDrops (p : Schema.Program) (f : Func) (rounds : Nat) : IO Unit := do
  let some initial := beginAt machine p 7 | failCase "missing entry"
  let mut c := initial
  let mut table : Table Nat := fun i => if i == 1 then some 100 else if i == 2 then some 200 else none
  let mut drops := []
  let mut waited := 0
  let mut called := 0
  let mut inside := false
  for _ in [0:512] do
    let mut take := false
    match c.live.stack with
    | .loop l .head _ :: _ =>
      if l.site == 3 then
        take := waited < rounds
        inside := false
      else
        unless l.site == 22 do failCase "unknown loop"
        take := !inside
        inside := true
    | .block w :: _ =>
      if let some (x,_) := machine.fetch w then
        take := x.site == 55 || (x.site == 48 && waited == rounds)
    | _ => pure ()
    let advice : Advice := {condition := take,moreTasks := true}
    let e := Raw.step machine p ⟨512,8⟩ advice c
    if let some j := pending f c.live.stack then
      unless table j == some (j*100) do failCase "drop without a live handle"
      table := update table (some j)
      drops := drops ++ [j]
    if ended e then
      unless e.status == .returned && drops == [2,1] && (table 1).isNone && (table 2).isNone &&
          waited == rounds && called == 4*rounds do failCase "incorrect release or branch"
      return
    unless (HostLive.FixedSlots.resume e).isSome do failCase "aborted raw step"
    if e.mark == .call then
      let up::rest := e.state.saved | failCase "missing continuation"
      if e.state.live.fid == 13 then
        unless e.state.live.unlock && table 1 == some 100 do failCase "invalid callback"
      called := called + 1
      c := {e.state with live := up,saved := rest}
    else
      if e.mark == .wait then
        unless e.state.live.waited && e.state.ticks == c.ticks do failCase "invalid lock wait"
        waited := waited + 1
      c := e.state
  failCase "trace too long"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let p ← program path
  let some f := p.fns[7]? | failCase "missing service"
  let some code := f.body | failCase "missing service body"
  unless p.package == "echo" && f.name.name == "serve_connection" && roots f == [1,2] &&
      check p f do failCase "service layout or flow"
  for n in [0,1,2] do traceDrops p f n
  let body := code.take (code.length-3)
  let [⟨.Drop ⟨2,[]⟩,57,sp⟩,second,last] := code.drop (code.length-3) | failCase "epilogue"
  let first : Stmt := ⟨.Drop ⟨2,[]⟩,57,sp⟩
  let edited := fun xs => check p {f with body := some xs}
  unless edited (body ++ [second,first,last]) do failCase "independent drop order"
  for bad in [body ++ [second,last],body ++ [first,first,last],body ++ [first,last,second],
              body ++ [first,second],body ++ [first,second,second,last]] do
    if edited bad then failCase "bad cleanup"
  let ordinary : Schema.Operand := .Copy 0
  let mutations : List StmtKind := [
    .Let 2 (.Use ordinary), .Assign ⟨1,[]⟩ ordinary, .Let 0 (.Use (.Copy 1)),
    .Let 0 (.Use (.Move 2)), .Let 0 (.Load ⟨4,[.Index 2]⟩), .Drop ⟨1,[.Deref]⟩,
    .Call (some 2) (.Fn 28) [.Value ordinary] [],
    .Call none (.Fn 28) [.Shared ⟨2,[.Deref]⟩] [],
    .Call none (.Fn 21) [.Shared ⟨1,[.Deref]⟩,.Value ordinary] [],
    .Call none (.Fn 21) [.Shared ⟨2,[.Deref]⟩,.Value (.Copy 1)] [],
    .WithLock none ⟨2,[.Deref]⟩ 13 [], .WithLock (some 2) ⟨1,[.Deref]⟩ 13 [],
    .If ordinary [first] [], .While [] ordinary [] [] [second] false, .Return none,
    .Spawn 3 14 [.Move 1], .Call none (.Fn 5) [.Mut ⟨2,[]⟩] []]
  for bad in mutations do
    if edited (⟨bad,100,sp⟩::code) then failCase "invalid handle use"
  let some atomic := p.fns[21]? | failCase "missing atomic declaration"
  if check {p with fns := p.fns.set 21 {atomic with intrinsic := none}} f ||
      edited (body ++ [first,second,⟨.Return (some (.Copy 1)),59,sp⟩]) ||
      check p {f with effects := []} then failCase "invalid interface or return"
  IO.println s!"Echo service 2 shared roots, 3 control traces, 2 drop orders, {mutations.length+8} rejections"
