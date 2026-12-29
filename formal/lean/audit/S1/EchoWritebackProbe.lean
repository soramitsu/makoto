import EchoWritebackCode

/-! Execute the original local instructions. At the shift boundary,
    compare the callee activation to its standalone arguments and use
    the completed callee store in the ordinary answer operation. -/
open Makoto.S1 Schema Raw Full Goal HostLive StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Machine.Obs := fun _ _ => []
private def tape : Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial
private def spec (p : Schema.Program) (s : Machine.Memory obs) (k : StmtKind) : IO (Machine.Change obs) := do
  let .ok d := Machine.perform p s k | failCase "ordinary operation"
  unless d.result.isNone && d.advice.valid && !d.advice.failed do failCase "unexpected advice"
  return d

private def trial (p : Schema.Program) (f : Func) (base : Block) (u k sent acc : Nat) : IO Unit := do
  let xs := (List.range 4096).map fun i => Int.ofNat (i % 251)
  let arg := EchoParse.input xs
  let locals := (List.replicate f.locals.length Full.empty).set 0 (number 17 .I64)
  let locals := (locals.set 4 arg).set 5 (number u .Usize)
  let locals := (locals.set 16 (number 42 .U64)).set 17 (number acc .U64)
  let locals := ((locals.set 18 (Full.bit false)).set 23 (number k .Usize)).set 27 (number sent .Usize)
  let s : Store := ⟨locals,[],[⟨4,[],20,4096,0⟩,⟨4,[],21,4096,u⟩]⟩
  let m : Calls.State := ⟨⟨7,s,[],[],none⟩,Calls.noInput,[],1⟩
  let mut ctx : Machine.Memory obs := ⟨m,Effects.World.finite [some 31],tape⟩
  let stop := sent < k
  let mut path := []
  for stmt in base.drop 9 do
    path := path ++ [stmt.site]
    let d ← spec p ctx stmt.kind
    ctx := d.data
    if stmt.site == 41 then
      unless d.advice.condition == decide stop do failCase "wrong short-write test"
      if stop then
        let .If _ yes _ := stmt.kind | failCase "branch"
        for arm in yes do
          path := path ++ [arm.site]
          ctx := (← spec p ctx arm.kind).data
        break
    if stmt.site == 44 then
      let child := ctx.calls
      let [up] := child.saved | failCase "caller not saved"
      let args := EchoShiftInput.args xs k u
      unless child.live.fid == 6 && child.room == 0 && child.live.store.locals.take 3 == args &&
          up.store.locals[4]? == some (EchoWriteback.blank 4096) && up.fid == 7 do
        failCase "wrong shift loan"
      let .success out := Calls.enter p 6 args ⟨200,1⟩ 500 | failCase "shift execution"
      let .ok back := Calls.answer p child out.memory.live.store out.value | failCase "answer"
      ctx := {ctx with calls := back.data}
      unless ctx.calls.live.fid == 7 && ctx.calls.saved.isEmpty && ctx.calls.room == 1 &&
          ctx.calls.live.store.locals[4]? == out.memory.live.store.locals[0]? do failCase "loan restoration"
  let endState := ctx.calls.live.store
  let finalCount := if stop then u else u-k
  let contents := if stop then xs else xs.drop k
  let some (Full.Value.node .array row) := endState.locals[4]? | failCase "array absent"
  unless path == (if stop then [36,37,38,39,40,41,42,43] else [36,37,38,39,40,41,44,45,46]) &&
      endState.locals[5]? == some (number finalCount .Usize) &&
      endState.locals[16]? == some (number 42 .U64) &&
      endState.locals[17]? == some (number (acc+sent : Nat) .U64) &&
      endState.locals[18]? == some (Full.bit (decide stop)) && row.length == 4096 &&
      row.take finalCount == (contents.take finalCount).map (fun x => number x .U8) &&
      endState.tickets == s.tickets && endState.inventory.isEmpty && ctx.world.history.isEmpty do
    failCase s!"writeback {u}/{k}/{sent}/{acc}"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoReceive.decode bs | failCase "decode"
  let some f := p.fns[7]? | failCase "worker"
  let some g := p.fns[6]? | failCase "shift"
  let some base := Worker.instructions f | failCase "loop"
  unless EchoWriteback.verifyBytes bs && !EchoWriteback.verifyBytes (bs ++ [0]) &&
      !EchoWriteback.verify {p with fns := p.fns.set 6 {g with params := []}} do
    failCase "released bytes or signature"
  for j in [5,17,18] do
    let some localDecl := f.locals[j]? | failCase "missing local"
    let bad := {f with locals := f.locals.set j {localDecl with isMutable := false}}
    if EchoWriteback.verify {p with fns := p.fns.set 7 bad} then failCase "non-writable local"
  for i in List.range 9 do
    let some original := base[9+i]? | failCase "missing instruction"
    let bad := base.set (9+i) {original with kind := .Break 0}
    if (EchoWriteback.recognize bad).isSome then failCase s!"mutant {i}"
  for (u,k,sent,acc) in [(4096,4096,0,0),(6,4,3,4090),(6,4,4,4090),(5,5,5,4091)] do
    trial p f base u k sent acc
  IO.println ("Echo writeback, 2 short writes, 2 completed shifts, changed code, " ++
    "signature, writable slots and bytes rejected")
