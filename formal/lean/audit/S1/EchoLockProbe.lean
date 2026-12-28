import EchoLockTrace

/-! Check the real echo callback, its entry transition and shared captures.
    A test frame supplies the two data slots and an external
    shared-mutex association, not a synthetic Full.Value for the mutex. -/
open Makoto.S1 Schema Raw.Full EchoLock
set_option autoImplicit false
set_option maxRecDepth 5000

private def failCheck {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def caller (x y : Int) : EchoLock.Frame :=
  let xs := ((List.replicate 38 empty).set 16 (number x .U64)).set 17 (number y .U64)
  ⟨⟨xs,[],[]⟩,fun j => if j = 1 then some 4 else none⟩

private def maximum : Int := 18446744073709551615
private def sample : List Int := [0,1,7,4096,maximum-1,maximum]

private def matchesUpdate (p : Schema.Program) (q : Request) (r s x y : Int) : Bool :=
  let after := min maximum (r+x)
  let sent := min after (min maximum (s+y))
  match EchoLock.run p ⟨64,2⟩ 100 q (stats r s) with
  | .ok (v,result) => decide (v = stats after sent) && decide (result = Raw.Full.unit) && statsValue v
  | .error _ => false

private def pair (p : Schema.Program) (a b : Request) (expected : V) : Bool :=
  match EchoLock.run p ⟨64,2⟩ 100 a (stats 0 0) with
  | .error _ => false
  | .ok (first,_) =>
    match EchoLock.run p ⟨64,2⟩ 100 b first with
    | .error _ => false
    | .ok (last,_) => decide (last = expected)

private def fault (p : Schema.Program) (b : Raw.Budget) (fuel : Nat) (q : Request) (old : V) :=
  match EchoLock.run p b fuel q old with
  | .ok _ => false
  | .error _ => true

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected echo.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bytes | failCheck "noncanonical or malformed Core"
  unless Raw.Full.StatsRefinement.recognize p 2 == some EchoLock.layout do
    failCheck "unexpected counter declaration"
  let some win := EchoLock.window p | failCheck "missing service loop"
  let some (stmt,next) := EchoLock.locate p | failCheck "missing lock"
  let c : Cursor := ⟨⟨7,[.block win],false,false⟩,[],0⟩
  let pause := Raw.step Raw.machine p ⟨65,3⟩ {moreTasks := true} c
  let acquired := Raw.step Raw.machine p ⟨65,3⟩ {moreTasks := true} pause.state
  unless pause.mark == .wait && pause.status == .switched && pause.state.ticks == 0 &&
      acquired.mark == .call && acquired.status == .running && acquired.state.live.fid == 13 &&
      acquired.state.live.unlock && acquired.state.ticks == 1 && next.pc == 17 do
    failCheck "unexpected lock transition"
  let mut count := 0
  for x in sample do
    for y in sample do
      let some q := capture p stmt (caller x y) | failCheck "missing capture"
      unless q.id == 4 && decide (q.got = number x .U64) && decide (q.put = number y .U64) do
        failCheck "changed captures"
      for (r,s) in [(0,0),(1,0),(1,1),(80,10),(maximum-1,0),(maximum-1,maximum-1),
          (maximum,1),(maximum,maximum)] do
        unless matchesUpdate p q r s x y do failCheck s!"record mismatch at {r} {s} {x} {y}"
        count := count + 1
  let some a := capture p stmt (caller 0 3) | failCheck "missing left"
  let some b := capture p stmt (caller 5 0) | failCheck "missing right"
  unless pair p a b (stats 5 0) && pair p b a (stats 5 3) do failCheck "lost intervening update"
  let frame := caller 1 2
  let some closure := p.fns[13]? | failCheck "missing callback"
  let some record := p.fns[16]? | failCheck "missing recorder"
  let invalid := {frame with store := {frame.store with locals := frame.store.locals.set 17 (bit false)}}
  let changed := {p with fns := p.fns.set 13 {closure with body := some []}}
  let impure := {p with fns := p.fns.set 16 {record with body := some [stmt]}}
  let flipped : Stmt := ⟨.WithLock none ⟨1,[.Deref]⟩ 13 [.Shared ⟨17,[]⟩,.Shared ⟨16,[]⟩],47,stmt.span⟩
  let refusals := [
    (capture p {stmt with site := 48} frame).isNone,
    (capture p flipped frame).isNone,
    (capture p stmt {frame with mutex := fun _ => none}).isNone,
    (capture p stmt {frame with mutex := fun _ => some 0}).isNone,
    (capture p stmt invalid).isNone,
    (capture p stmt (caller (-1) 0)).isNone,
    (capture p stmt (caller 0 (maximum+1))).isNone,
    (capture changed stmt frame).isNone,
    (capture impure stmt frame).isNone,
    fault p ⟨64,1⟩ 100 a (stats 0 0),fault p ⟨1,2⟩ 100 a (stats 0 0),
    fault p ⟨64,2⟩ 0 a (stats 0 0),fault p ⟨64,2⟩ 100 a Raw.Full.unit]
  unless refusals.all id && refusals.length == 13 do failCheck "bad lock case accepted"
  IO.println s!"echo: lock at 47, {count} callback runs, 2 orders and 13 refusals OK"
