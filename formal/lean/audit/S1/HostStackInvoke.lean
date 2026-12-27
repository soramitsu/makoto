import HostFlowSelection
import HostReadyInputs

/-! Run the released Gate and Files functions and their direct callees.
    Each admitted reply is synthetic. Replay the control cursor beside
    the actual driver history to inspect suspension and return. -/
open Makoto.S1 Schema Raw Full HostLive
open HostLive.Samples (program failCase)
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def observe : Machine.Obs := fun _ _ => []

/-- A separate unrequested site makes the tape position observable
    even when two consecutive admitted responses would coincide. -/
private def marker : HostLive.Site :=
  ⟨.Random,1,999,[.buffer 0 [0],.scalar .Usize 1],some 0,[0]⟩

private abbrev Script := List (HostOp × Host.Reply)
private def script (xs : Script) : Machine.Tape observe := fun n a =>
  let r := if a.callee == marker.callee then Host.Reply.mk 0 [⟨n%256,by omega⟩]
    else (xs[n]?).map Prod.snd |>.getD ⟨-83,[]⟩
  if h : Host.Admitted observe a.call a.initial r then ⟨r,h⟩
  else Host.fallback observe a.call a.initial

private structure Entry where
  fid : Nat
  name : String
  target : Nat
  callee : String
  site : Nat
  dst : Nat
  test : Nat → Bool

private def gate : Entry := ⟨5,"draw",8,"accepts",8,7,(· != 0)⟩
private def files : Entry := ⟨6,"files",5,"expected",30,19,(· == 37)⟩

private def root (p : Schema.Program) (entry : Entry) : IO Func := do
  let some f := p.fns[entry.fid]? | failCase "no caller"
  let some g := p.fns[entry.target]? | failCase "no callee"
  let slots := [entry.fid,entry.target]
  unless f.name.name == entry.name && g.name.name == entry.callee && f.params.isEmpty &&
      decide (f.ret = .Int .U8) && decide (g.ret = .Bool) && StaticFlow.selection p slots do
    failCase s!"unchecked call graph {entry.name}"
  if StaticFlow.selection p [entry.fid] || StaticFlow.selection p (slots ++ [p.fns.length]) ||
      StaticFlow.selection {p with fns := p.fns.set entry.target {g with body := none}} slots then
    failCase "unchecked target admitted"
  return f

private def checkHost (p : Schema.Program) (f : Func) (k : StmtKind) (scripted : HostOp × Host.Reply)
    (before after : Machine.Memory observe) : IO Unit := do
  let some (_,a) := Machine.check p before.calls k | failCase "host preparation"
  let r := (before.tape 0 a).val
  unless a.op == scripted.1 && r.status == scripted.2.status && r.written == scripted.2.written &&
      decide (Host.Admitted observe a.call a.initial scripted.2) &&
      after.calls.live.store.locals[a.dst]? == some (number r.status .I64) &&
      after.world.history == (Host.charge a.call.op before.world).history do
    failCase "changed host reply or effect"
  match a.op,r.written with
  | .Random,[byte] =>
    unless a.slot == some 0 && a.call.n == 1 &&
        after.calls.live.store.locals[0]? == some (encode [byte]) do failCase "random byte"
  | .ReadAt,[byte] =>
    unless a.slot == some 4 && a.call.start == 1 && a.call.n == 1 && a.old == [7,7,7] &&
        after.calls.live.store.locals[4]? == some (encode [7,byte,7]) do failCase "file read window"
  | .Temporary,[] | .Write,[] | .Close,[] => pure ()
  | _,_ => failCase "unexpected effect"
  let bad : Host.Reply := ⟨-4096,r.written⟩
  if (HostLive.step p f k observe before.calls.live.store before.world bad).isSome then
    failCase "out of range host status"

private def sameStore (s t : Store) : Bool :=
  s.locals == t.locals && s.tickets == t.tickets && s.retired == t.retired

private def entered (entry : Entry) (s t : Calls.State) (byte : Nat) : IO Unit := do
  let [saved] := t.saved | failCase "no suspended caller"
  unless s.saved.isEmpty && s.live.fid == entry.fid && saved.fid == entry.fid &&
      sameStore s.live.store saved.store && !saved.store.tickets.isEmpty &&
      t.live.fid == entry.target && t.live.dst == some entry.dst &&
      t.live.store.locals == [number byte .U8,empty] && t.live.store.tickets.isEmpty &&
      t.live.views.isEmpty && t.live.back.isEmpty && s.room == 1 && t.room == 0 do
    failCase "incorrect callee entry or suspended locals"

private def resumed (entry : Entry) (s t : Calls.State) (byte : Nat) : IO Unit := do
  let [saved] := s.saved | failCase "no suspended frame on return"
  let result := bit (entry.test byte)
  let updated := {saved.store with locals := saved.store.locals.set entry.dst result}
  unless s.live.store.locals == [number byte .U8,result] && t.live.fid == entry.fid &&
      t.saved.isEmpty && t.room == 1 && sameStore updated t.live.store do
    failCase "incorrect restored caller"

private def current (c : Raw.Config Window) : Option Stmt := do
  let .block w::_ := c.live.stack | none
  return (← Raw.machine.fetch w).1

private def invoke (p : Schema.Program) (entry : Entry) (f : Func) (xs : Script)
    (expected : List Nat) (value : Nat) : IO (Nat × Nat × Nat) := do
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some initial := Raw.beginAt Raw.machine p entry.fid | failCase "entry control"
  let start := fun b => Machine.Memory.mk (Calls.boot f entry.fid s b (fun _ => some 41))
    (Effects.World.finite [some 73]) (script xs)
  let run := fun b => Full.drive Raw.machine (Machine.engine observe) p f b 256 initial (start b)
  let b : Raw.Budget := ⟨160,2⟩
  let .success answer := run b | failCase s!"{entry.name} failed at depth two"
  unless answer.value == number value .U8 && answer.choices.length == answer.history.length &&
      Calls.finish p answer.memory.calls answer.value do failCase s!"wrong {entry.name} result"
  let mut c := initial
  let mut prev := start b
  let mut hosts := 0
  let mut nested := 0
  let mut first := 0
  for adv in answer.choices, mem in answer.history do
    let event := Raw.step Raw.machine p b adv c
    if let some stmt := current c then
      if Machine.marked p stmt.kind then
        let some item := xs[hosts]? | failCase "extra host request"
        checkHost p f stmt.kind item prev mem
        hosts := hosts+1
    if event.mark == .call then
      let some byte := expected[nested]? | failCase "extra helper call"
      unless Full.place Raw.machine c.live.stack == entry.site do failCase "wrong helper call site"
      if nested == 0 then
        first := c.ticks+1
        let shallow := {b with depth := 1}
        unless !Full.spent Raw.machine shallow c &&
            (Raw.step Raw.machine p shallow adv c).status == .abort .depth do
          failCase "wrong control depth fault"
        let noRoom := {prev with calls := {prev.calls with room := 0}}
        let .error .limit := Full.effectAt Raw.machine (Machine.engine observe) p f noRoom c.live.stack
          | failCase "wrong effect depth fault"
      entered entry prev.calls mem.calls byte
      nested := nested+1
    else if prev.calls.live.fid == entry.target && mem.calls.live.fid == entry.fid then
      let some byte := expected[nested-1]? | failCase "unexpected return"
      resumed entry prev.calls mem.calls byte
    else if prev.calls.live.fid == entry.target then
      let [prior] := prev.calls.saved | failCase "missing saved state"
      let [held] := mem.calls.saved | failCase "lost saved state"
      unless sameStore prior.store held.store do failCase "changed suspended caller"
    unless event.state.live.fid == mem.calls.live.fid &&
        (event.state.saved.map (·.fid)) == (mem.calls.saved.map (·.fid)) &&
        mem.calls.saved.length + mem.calls.room == 1 && Calls.shape p mem.calls &&
        (Calls.engine.books mem.calls).isEmpty && mem.calls.input 0 == some 41 &&
        mem.world.input 0 == some 73 && mem.world.history.length == hosts &&
        (mem.tape 0 marker).val.written == [⟨hosts%256,by omega⟩] do
      failCase "unsynchronized stack or effect stream"
    c := event.state
    prev := mem
  unless nested == expected.length && hosts == xs.length && answer.state.ticks == c.ticks &&
      answer.state.saved.isEmpty && answer.memory.calls.saved.isEmpty do failCase "trace length"
  if expected.isEmpty then
    let .success shallow := run {b with depth := 1} | failCase "blocked without a direct call"
    unless shallow.value == answer.value && shallow.memory.world.history == answer.memory.world.history do
      failCase "changed noncalling path"
  else
    let .rejected .limit i t := run {b with depth := 1} | failCase "depth one accepted"
    unless i == entry.site && t == first do failCase "wrong depth stop"

  return (nested,hosts,if expected.isEmpty then 0 else 1)

private def random (z : Int) (byte : Fin 256) : HostOp × Host.Reply := (.Random,⟨z,[byte]⟩)
private def fileOps (z : Int) (byte : Fin 256) : Script :=
  [(.Temporary,⟨73,[]⟩),(.Write,⟨1,[]⟩),(.ReadAt,⟨z,[byte]⟩),(.Close,⟨0,[]⟩)]

def main (args : List String) : IO Unit := do
  let [gpath,fpath] := args | failCase "expected gate.json and files.json"
  let g ← program gpath
  let p ← program fpath
  unless g.package == "gate" && p.package == "files" do failCase "wrong packages"
  let draw ← root g gate
  let file ← root p files
  let trials : List (Schema.Program × Entry × Func × Script × List Nat × Nat) :=
    [(g,gate,draw,[random 0 255],[255],255),
     (g,gate,draw,[random 0 0,random 0 37],[0,37],37),
     (g,gate,draw,[random (-4095) 55,random 0 0,random 0 9],[0,9],9),
     (p,files,file,fileOps 1 37,[37],0),
     (p,files,file,fileOps 1 42,[42],2),
     (p,files,file,fileOps 0 37,[],2),
     (p,files,file,[(.Temporary,⟨-1,[]⟩)],[],1)]
  let mut nested := 0
  let mut limits := 0
  let mut hosts := 0
  for (pkg,entry,f,xs,expected,value) in trials do
    let (calls,n,rejected) ← invoke pkg entry f xs expected value
    nested := nested + calls
    hosts := hosts + n
    limits := limits + rejected
  unless trials.length == 7 && nested == 7 && limits == 5 && hosts == 19 do
    failCase "changed stack coverage"
  IO.println (s!"gate and files {trials.length} depth-two returns, {nested} nested calls, " ++
    s!"{limits} depth limits, {trials.length-limits} shallow returns, " ++
    s!"{hosts} host requests, {hosts} invalid replies, 6 selection controls")
