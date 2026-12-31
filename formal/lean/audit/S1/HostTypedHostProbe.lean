import HostTypedReserve
import HostTypedHost
import HostReserveRun
import HeapRecords

/-! Replay real host requests and allocation decisions. The synthetic
    reservation caller uses Gate's unmodified draw function twice.
    The Files clock path is checked separately because the scheduler
    also recognizes its steady-clock and sleep operations. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def obs : HostBox.Obs := fun _ _ => []
private abbrev Memory := HostBox.Memory obs
private abbrev Request := HostBox.Request obs
private abbrev Witness := Raw.Full.Answer Raw.Window Memory Raw.Full.Value

private def tape (xs : List Host.Reply) : HostLive.Machine.Tape obs := fun i a =>
  let r := xs[i]?.getD ⟨-4094,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def request (i : Nat) (xs : List Host.Reply) (grants : List Bool := []) : Request :=
  ⟨i,[],⟨180,8⟩,300,fun j => grants[j-19]?.getD false,19,tape (xs ++ [⟨507,[]⟩]),
    ⟨fun _ => some 53,3,[41],[42],[.net]⟩,fun k => some ((k+24).toUInt8)⟩

private def source (root name : String) : IO Program := do
  let bs := (← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".json"))).data.toList
  let some p := Raw.decodeAll bs | fail s!"decode {name}"
  unless p.package == name do fail s!"package {name}"
  return p

private def gateReplies : List Host.Reply := [⟨-22,[173]⟩,⟨0,[0]⟩,⟨0,[251]⟩]
private def arg (n : Int) : Host.Reply := ⟨n,[65,0,67,255]⟩
private def env (n : Int) : Host.Reply := ⟨n,[69,78,86,10]⟩
private def timing : List Host.Reply :=
  [arg 4,env 4,⟨12345,[]⟩,⟨90,[]⟩,⟨0,[]⟩,⟨95,[]⟩]
private def disk (byte : Fin 256) (read : Int := 1) : List Host.Reply :=
  [⟨23,[]⟩,⟨1,[]⟩,⟨read,[byte]⟩,⟨0,[]⟩]

private def reserve (p : Program) : IO Program := do
  let n := p.fns.length
  let byte : Schema.Ty := .Int .U8
  let vec := Schema.Ty.Vec byte
  let some ops := [.VecNew,.VecTryReserve].mapM (Heap.Contracts.record byte "u8") |
    fail "heap declarations"
  let span := Span.mk 0 0 0
  let types := [vec,vec,byte,.Int .Usize,.Bool,byte,.Int .Usize,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 1) span
  let draw := fun i => [
    StmtKind.Call (some i) (.Fn 5) [] [],
    .Let (i+1) (.Cast (.Copy i) .Usize false),
    HostReserve.kind (i+2) (n+1) 1 (.Copy (i+1))]
  let instructions :=
    [StmtKind.Call (some 0) (.Fn n) [] [],.Let 1 (.Use (.Move 0))] ++ draw 2 ++ draw 5 ++
    [.Return (some (.Move 1))]
  let body := instructions.zipIdx.map fun x => Stmt.mk x.1 x.2 span
  let f : Func := ⟨⟨"main","sample"⟩,true,false,false,false,[],[],vec,locals,
    [],[],none,[],[.Alloc,.Rand],some body,none,false,span⟩
  let q := {p with fns := p.fns ++ ops ++ [f],entry := some (n+2)}
  let some (size,x) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encode"
  let bytes := (List.range size).map fun i => (x >>> (8*i)).toUInt8
  let some r := Raw.decodeAll bytes | fail "decode allocation caller"
  return r

private structure Sample where
  fid : Nat
  replies : List Host.Reply
  ops : List HostOp
  result : Raw.Full.Value
  steps : Nat
  fuel : Nat
  depth : Nat
  grants : List Bool := []

private def Sample.req (x : Sample) : Request :=
  {request x.fid x.replies x.grants with budget := ⟨x.steps,x.depth⟩,fuel := x.fuel}

private def clock : HostLive.Site := ⟨.UnixSeconds,0,0,[],none,[]⟩

private def snapshot (m : Memory) :=
  let record := fun (a : Calls.Act) =>
    (a.fid,a.views,a.back,a.dst,a.store.locals,a.store.retired,a.store.tickets)
  let c := m.host.calls
  let w := m.host.world
  ((record c.live,c.saved.map record,c.room,(List.range 4).map c.input),
    (w.cursor,w.stdout,w.stderr,w.history,w.input 3),
    m.next,m.stock,(m.host.tape 0 clock).val.status)

private def answerView (a : Network.Answer Raw.Full.Value) :=
  let r := a.localStep
  ((r.condition,r.arm,r.valid,r.failed,r.moreTasks,r.switches,r.folded),
    a.allocation,a.arg,a.value,a.replacement)

private def checkHost (p : Program) (m t : Memory) (k : StmtKind) (op : HostOp)
    (r : Host.Reply) : IO Unit := do
  let some (_,a) := HostLive.Machine.check p m.host.calls k | fail "host arguments"
  if op == .Sleep && a.actuals != [.scalar .U32 5] then fail "sleep duration"
  let actual := (m.host.tape 0 a).val
  let store := m.host.calls.live.store
  let updated := t.host.calls.live.store
  unless a.op == op && decide (Host.Admitted obs a.call a.initial r) &&
      r.status == actual.status && r.written == actual.written &&
      updated.locals[a.dst]? == some (number r.status .I64) &&
      t.host.world.history == (Host.charge a.call.op m.host.world).history &&
      t.next == m.next && t.stock == m.stock do fail "host status, effect or allocation"
  if let some i := a.slot then
    let bytes := (Host.applyReply a.call a.initial r).buf
    unless updated.locals[i]? == some (HostLive.encode bytes) do fail "host write"
  for invalid in [{r with status := 9223372036854775808},{r with written := 0::r.written}] do
    if (HostLive.finish obs store m.host.world a invalid).isSome then fail "malformed host reply"

private def inspect (p : Program) (x : Sample) (out : Witness) (start : Memory) : IO (List Nat) := do
  let some init := Raw.beginAt Raw.machine p x.fid | fail "control"
  let mut q := init
  let mut m := start
  let mut calls := 0
  let mut timers := []
  for a in out.choices, t in out.history, i in [:x.fuel] do
    let mut external := false
    if let .block w :: _ := q.live.stack then
      if let some (instr,_) := Raw.machine.fetch w then
        if HostLive.Machine.marked p instr.kind then
          let some op := x.ops[calls]? | fail "extra host op"
          let some r := x.replies[calls]? | fail "extra host response"
          checkHost p m t instr.kind op r
          calls := calls+1
          external := true
          match Network.command Raw.machine p q with
          | .steady | .sleep true => timers := i::timers
          | .ordinary => pure ()
          | _ => fail "unexpected scheduled service"
    if !external && t.host.world.history != m.host.world.history then fail "unrequested effect"
    q := (Raw.step Raw.machine p x.req.budget a q).state
    m := t
  unless calls == x.ops.length && calls == x.replies.length && q.ticks == x.steps &&
      (m.host.tape 0 clock).val.status == 507 && m.host.world.cursor == 3 &&
      m.host.world.stdout == [41] && m.host.world.stderr == [42] &&
      m.host.calls.input 0 == some 24 && m.host.world.input 3 == some 53 do
    fail "consumed suffix or changed unrelated state"
  return timers.reverse

private def matchesRun {C : Type} (s : Network.System C Raw.Full.Value)
    (seed : Seed) (x : Sample) (logs : Nat) : Bool :=
  let t := s.pool
  match t.stop with
  | .returned v =>
    v == x.result && t.seed == seed && t.spent == x.steps && (s.stack 1).isNone &&
    t.current.id == 1 && t.next == 2 && t.rest.isEmpty && t.locks.isEmpty &&
    t.now == 0 && t.newCell == 1 && t.log.length == logs &&
      t.log.all fun (i,r) => match r with
        | .data v => i == 1 && v == unit
        | _ => false
  | _ => false

private def replay {C : Type} (cur : Raw.Cursor C) (p : Program) (x : Sample)
    (f : Func) (m : Memory) (out : Witness) (timers : List Nat) : IO Unit := do
  let a := x.req
  let seed : Seed := 197
  let start := Network.initial cur p x.fid seed
  let eng := HostReserve.engine obs a.oracle
  let some play := Typed.play cur eng p f a.budget codes unit x.fuel start m |
    fail s!"{p.package}/{x.fid} playback"
  let turns := Typed.supply unit out.value out.choices
  let run := Network.run cur p a.budget codes start
  unless matchesRun play.state seed x timers.length && matchesRun (run turns) seed x timers.length &&
      play.answers.map answerView == turns.map answerView &&
      snapshot play.data == snapshot out.memory &&
      play.history.map snapshot == out.history.map snapshot do fail "typed playback mismatch"
  if x.ops.contains .Sleep then
    let [first,sleep,last] := timers | fail "wrong clock count"
    let some w := turns[first]? | fail "first steady clock"
    let some u := turns[sleep]? | fail "sleep"
    let some v := turns[last]? | fail "second steady clock"
    -- The default supply carries zero scheduler arguments. Separately
    -- exercise the actual 90 ms, 5 ms delay and 95 ms observations.
    let early := number 90 .I64
    let late := number 95 .I64
    let begin := turns.set first {w with arg := 90,value := early}
    let timed := (begin.set sleep {u with arg := 5}).set last {v with arg := 95,value := late}
    let z := run timed
    let .returned result := z.pool.stop | fail "clock replay"
    let [(1,.data hi),(1,.data status),(1,.data lo)] := z.pool.log | fail "clock log"
    unless result == x.result && z.pool.now == 95 && z.pool.spent == x.steps &&
        hi == late && status == codes.ok && lo == early do fail "clock"
    let .deadlock := (run (turns.set sleep {u with arg := never})).pool.stop | fail "blocking sleep"
  else if !timers.isEmpty then fail "unexpected clock"

private def refusal (p : Program) (a : Request) (why : Raw.Full.Fault) : IO Unit := do
  let .rejected reason _ _ := HostReserve.enter p a | fail "accepted bad request"
  unless reason == why do fail s!"unexpected refusal {repr reason}"
  if (Typed.runReserve p a codes 197).isSome then fail "entry accepted bad playback"
  if a.budget.depth == 0 then return
  let some f := p.fns[a.fid]? | fail "missing function"
  let some store := Calls.prepare p f a.args | fail "argument setup"
  let m := HostBox.start a f store
  let start := Network.initial Raw.machine p a.fid 197
  let eng := HostReserve.engine obs a.oracle
  if (Typed.play Raw.machine eng p f a.budget codes unit a.fuel start m).isSome then
    fail "accepted bad playback"

private def exercise (p : Program) (x : Sample) : IO Witness := do
  let a := x.req
  let tag := s!"{p.package}/{a.fid}/{x.fuel}"
  let some f := p.fns[a.fid]? | fail s!"{tag} entry"
  let some s := Calls.prepare p f [] | fail s!"{tag} preparation"
  let m := HostBox.start a f s
  let .rejected .invalid .. := Calls.enter p a.fid [] a.budget a.fuel a.input |
    fail s!"{tag} plain calls accepted a host operation"
  let .success out := HostReserve.enter p a | fail s!"{tag} mixed execution"
  unless out.value == x.result && out.state.ticks == x.steps && out.choices.length == x.fuel &&
      out.history.length == x.fuel && out.state.saved.isEmpty &&
      (!x.grants.isEmpty || (out.memory.next == 19 && out.memory.stock == m.stock)) do
    fail s!"{tag} wrong answer"
  let timers ← inspect p x out m
  if Typed.noTimers p then
    let some log := Typed.runReserve p a codes 197 | fail "entry replay"
    unless matchesRun log.state 197 x 0 && snapshot log.data == snapshot out.memory &&
        log.history.map snapshot == out.history.map snapshot &&
        log.answers.map answerView == (Typed.supply unit out.value out.choices).map answerView do
      fail "entry replay mismatch"
  replay Raw.source p x f m out timers
  replay Raw.machine p x f m out timers
  for short in [{a with budget := ⟨x.steps-1,x.depth⟩},{a with fuel := x.fuel-1},
      {a with budget := ⟨x.steps,x.depth-1⟩}] do
    refusal p short .limit
  return out

private def randomCases (p : Program) : IO Unit := do
  for x in ([
      ⟨5,gateReplies,List.replicate 3 .Random,number 251 .U8,37,52,2,[]⟩,
      ⟨6,gateReplies,List.replicate 3 .Random,number 0 .U8,45,61,3,[]⟩,
      ⟨5,[⟨0,[95]⟩],[.Random],number 95 .U8,18,21,2,[]⟩,
      ⟨6,[⟨0,[95]⟩],[.Random],number 0 .U8,26,30,3,[]⟩] : List Sample) do
    let _ ← exercise p x
  -- No nonzero draw in the available budget.
  for i in [5,6] do
    refusal p (request i (List.replicate 60 ⟨0,[0]⟩)) .limit
  let some random := p.fns[9]? | fail "random declaration"
  let q := {p with fns := p.fns.set 9 {random with effects := []}}
  refusal q (request 6 gateReplies) .invalid

private def fileCases (p : Program) : IO Unit := do
  let fileOps : List HostOp := [.Temporary,.Write,.ReadAt,.Close]
  let timeOps : List HostOp := [.Arg,.EnvGet,.UnixMs,.SteadyMs,.Sleep,.SteadyMs]
  for x in ([
      ⟨7,[arg 0],[.Arg],number 3 .U8,7,7,1,[]⟩,
      ⟨7,[arg 4,env 0],[.Arg,.EnvGet],number 4 .U8,13,14,1,[]⟩,
      ⟨6,[⟨-1,[]⟩],[.Temporary],number 1 .U8,6,6,1,[]⟩,
      ⟨6,disk 199 (-13),fileOps,number 2 .U8,28,33,1,[]⟩,
      ⟨6,disk 37,fileOps,number 0 .U8,34,39,2,[]⟩,
      ⟨7,timing ++ [⟨-1,[]⟩],timeOps ++ [.Temporary],number 1 .U8,40,45,2,[]⟩,
      ⟨7,timing ++ disk 37,timeOps ++ fileOps,number 0 .U8,68,78,3,[]⟩,
      ⟨7,timing ++ disk 39,timeOps ++ fileOps,number 2 .U8,68,78,3,[]⟩] : List Sample) do
    let out ← exercise p x
    if x.fid == 6 && x.steps == 28 then
      unless out.memory.host.calls.live.store.locals[4]? ==
          some (HostLive.encode [7,199,7]) do fail "failed read changed bytes outside its window"

private def stockCut (p : Program) (a : Request) (stock : List Nat) (site : Nat) : IO Unit := do
  let some f := p.fns[a.fid]? | fail "allocation caller"
  let some store := Calls.prepare p f [] | fail "empty arguments"
  let some q := Raw.beginAt Raw.machine p a.fid | fail "allocation entry"
  let m := {HostBox.start a f store with stock}
  let eng := HostReserve.engine obs a.oracle
  let .rejected .limit i _ := drive Raw.machine eng p f a.budget a.fuel q m |
    fail "missing stock limit"
  let start := Network.initial Raw.machine p a.fid 197
  unless i == site && (Typed.play Raw.machine eng p f a.budget codes unit a.fuel start m).isNone do
    fail "wrong stock refusal"

private def mixedCases (p : Program) : IO Unit := do
  let q ← reserve p
  let some i := q.entry | fail "wrapper entry"
  for a in [false,true] do
    for b in [false,true] do
      for n in ([3,7] : List (Fin 256)) do
        let ask := !a || n > 5
        let grow := b && ask
        let issued := a.toNat + grow.toNat
        let capacity := if grow then (if a then 10 else n.val) else if a then 5 else 0
        let id := if issued == 0 then none else some issued
        let result := Raw.Full.Value.node (.vec id capacity) []
        let x : Sample := ⟨i,[⟨0,[5]⟩,⟨0,[n]⟩],[.Random,.Random],result,45,51,3,[a,b]⟩
        let out ← exercise q x
        let mem := out.memory
        let s := mem.host.calls.live.store
        unless mem.next == 20+ask.toNat && mem.stock == List.range' (1+issued) (51-issued) &&
            s.locals[4]? == some (bit a) && s.locals[7]? == some (bit (!ask || b)) &&
            s.retired == (if issued == 2 then [1] else []) &&
            (out.value.owners ++ s.retired).mergeSort == List.range' 1 issued do
          fail "growth, refusal or retirement mismatch"
        stockCut q x.req [] 4
        if a then stockCut q x.req [1] 7

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  for name in ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
      "pair","search","tls","transfer","workspace"] do
    let p ← source root name
    unless Typed.noTimers p == (name != "files") do fail s!"timer classification {name}"
  IO.println "Of 15 Windows programs only Files requires clock handling."
  let gate ← source root "gate"
  let files ← source root "files"
  unless gate.entry == some 6 && files.entry == some 7 do fail "unexpected entry"
  randomCases gate
  fileCases files
  mixedCases gate
  IO.println "12 Windows host runs and 8 decoded reservation cases agreed on both cursors."
  IO.println "Checked 63 host responses and rejected 126 malformed replies."
  IO.println "Three Files clock paths replayed per cursor."
  IO.println "60 short budgets, 12 stock cuts, two stalled draws and a bad declaration rejected."
