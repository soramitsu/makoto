import HostFlowSelection
import HostReadyInputs

/-! Run Gate's actual entry with its nested calls and a chosen sequence
    of admissible Random replies. Read the two projected console events
    at their reached instruction and pre-store. They are not writes to
    the host world or an external terminal. -/
open Makoto.S1 Schema Raw Full HostLive
open HostLive.Samples (program failCase)
set_option autoImplicit false

private def observe : Machine.Obs := fun _ _ => []
private abbrev ReplyByte := Int × Fin 256

private def script (xs : List ReplyByte) : Machine.Tape observe := fun n a =>
  let (status,byte) := xs[n]?.getD (-83,43)
  let r : Host.Reply := ⟨status,[byte]⟩
  if ok : Host.Admitted observe a.call a.initial r then ⟨r,ok⟩
  else Host.fallback observe a.call a.initial

private def selection (p : Schema.Program) : IO Func := do
  let some f := p.fns[6]? | failCase "missing main"
  let ids := [5,6,7,8]
  unless p.package == "gate" && p.entry == some 6 && f.name.modName == "main" &&
      f.name.name == "main" && StaticFlow.selection p ids do failCase "Gate entry not selected"
  for i in [5,8] do
    if StaticFlow.selection p (ids.erase i) then failCase "accepted missing nested callee"
  for i in [3,4] do
    let some g := p.fns[i]? | failCase "missing console declaration"
    let q := {p with fns := p.fns.set i {g with effects := []}}
    if StaticFlow.selection q ids then failCase "unchecked console declaration"
  let lost := {p with fns := p.fns.set 6 {f with effects := [.Rand]}}
  if StaticFlow.selection lost ids then failCase "unchecked caller effect"
  return f

private def exercise (p : Schema.Program) (f : Func) (replies : List ReplyByte)
    (expected : Fin 256) (ticks fuel : Nat) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "invalid setup"
  let some c := Raw.beginAt Raw.machine p 6 | failCase "no start"
  let b : Raw.Budget := ⟨ticks,3⟩
  let start := fun depth => Machine.Memory.mk (obs := observe)
    (Calls.boot f 6 s {b with depth} (fun _ => some 19)) (Effects.World.finite [some 41]) (script replies)
  let run := fun fuel steps depth => Full.drive Raw.machine (Machine.engine observe) p f
    ⟨steps,depth⟩ fuel c (start depth)
  let .success answer := run fuel ticks b.depth | failCase "no return"
  unless answer.state.ticks == ticks && answer.history.length == fuel do failCase "incorrect cost"
  unless answer.value == number 0 .U8 && answer.state.saved.isEmpty &&
      answer.memory.calls.live.store.locals[0]? == some (number expected.val .U8) &&
      answer.memory.calls.live.store.locals[1]? == some (number expected.val .U8) &&
      Calls.finish p answer.memory.calls answer.value && answer.choices.length == fuel do
    failCase "wrong main result"
  let mut prev := start b.depth
  let mut ctrl := c
  let mut draws := 0
  let mut predicates := 0
  let mut firstTest := 0
  let mut events : List (Nat × List Nat) := []
  for (advice,mem) in answer.choices.zip answer.history do
    if let .block x :: _ := ctrl.live.stack then
      if let some (stmt,_) := Raw.machine.fetch x then
        if let .Call dst (.Fn i) args ghosts := stmt.kind then
          if Machine.marked p stmt.kind then
            let some (_,a) := Machine.check p prev.calls stmt.kind | failCase "not prepared"
            let some (status,byte) := replies[draws]? | failCase "unexpected extra draw"
            let r := (prev.tape 0 a).val
            unless ctrl.live.fid == 5 && stmt.site == 2 && a.op == .Random && a.slot == some 0 &&
                a.dst == 1 && a.call.n == 1 && r.status == status && r.written == [byte] &&
                mem.calls.live.store.locals[0]? == some (encode [byte]) &&
                mem.calls.live.store.locals[1]? == some (number status .I64) &&
                (mem.tape 0 a).val.status == (replies[draws+1]?.getD (-83,43)).1 do
              failCase "incorrect Random dispatch or write"
            draws := draws+1
          else if let some out := Calls.printSite p dst i args ghosts then
            let some (.inl bytes) := out.event prev.calls.live.store | failCase "missing text"
            unless ctrl.live.fid == 6 && ctrl.saved.isEmpty &&
                prev.calls.live.store.locals == mem.calls.live.store.locals &&
                prev.calls.live.store.locals[1]? == some (number expected.val .U8) do
              failCase "unexpected console state"
            events := events ++ [(stmt.site,bytes)]
          else if i == 8 then
            unless draws > 0 && (replies[draws-1]?).any (fun x => x.1 == 0) &&
                mem.calls.live.fid == 8 && mem.calls.saved.length == 2 do
              failCase "predicate called without success"
            if predicates == 0 then firstTest := ctrl.ticks+1
            predicates := predicates+1
          else unless i == 5 && mem.calls.live.fid == 5 && mem.calls.saved.length == 1 do
            failCase "unexpected nested target"
    ctrl := (Raw.step Raw.machine p b advice ctrl).state
    unless mem.world.history == List.replicate draws Effect.rand && mem.world.stdout.isEmpty &&
        mem.world.stderr.isEmpty && mem.world.cursor == 0 && mem.world.input 0 == some 41 &&
        mem.calls.input 0 == some 19 && Calls.shape p mem.calls && (Calls.engine.books mem.calls).isEmpty &&
        ctrl.live.fid == mem.calls.live.fid && ctrl.saved.length == mem.calls.saved.length do
      failCase "wrong frame, effects, input or ownership"
    prev := mem
  unless draws == replies.length && predicates == (replies.filter (fun x => x.1 == 0)).length &&
      ctrl.ticks == ticks && events == [(2,[110,111,110,122,101,114,111]),(3,[10])] do
    failCase "incorrect history or projected text"
  for (n,steps,depth,site,time) in [(fuel-1,ticks,3,8,ticks-1),(fuel,ticks-1,3,8,ticks),
      (fuel,ticks,1,0,1),(fuel,ticks,2,8,firstTest)] do
    let .rejected .limit atSite atTime := run n steps depth | failCase "missing limit"
    unless atSite == site && atTime == time do failCase s!"limit {atSite}/{atTime} vs {site}/{time}"
  IO.println s!"gate main draws {draws}, tests {predicates}, ticks {ticks}, fuel {fuel}, projected nonzero LF"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected gate.json"
  let p ← program path
  let f ← selection p
  exercise p f [(0,7)] 7 26 30
  exercise p f [(-4095,19),(0,0),(-1,255),(0,41)] 41 52 74
  exercise p f [(0,0),(0,0),(0,255)] 255 50 66
