import HostTypedClock

/-! Check the two clock reads, the intervening sleep and the
    reached Files branch against the original decoded entry.
    Additional copies replace only the sleep service and operand. -/
open Makoto.S1 Schema Cooperative Network Raw.Full
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨number 0 .I64,bit true,bit false⟩
private def obs : HostLive.Machine.Obs := fun _ _ => []
private abbrev Memory := HostLive.Machine.Memory obs
private abbrev Outcome := Raw.Full.Answer Raw.Window Memory Raw.Full.Value
private def eng := HostLive.Machine.engine obs
private def sentinel : HostLive.Site := ⟨.UnixSeconds,0,0,[],none,[]⟩

private structure Sample where
  first : Int
  second : Int
  sleep : Int := 0
  byte : Fin 256 := 37
  deadline : Option Nat := none

private def Sample.openFile (x : Sample) :=
  x.first >= 0 && x.sleep == 0 && x.second > x.first

private def Sample.result (x : Sample) :=
  number (if !x.openFile then 5 else if x.byte == 37 then 0 else 2) .U8

private def Sample.limits (x : Sample) : Nat × Nat × Nat :=
  if x.first < 0 then (31,35,1)
  else if x.sleep != 0 then (32,36,1)
  else if x.second ≤ x.first then (33,37,1)
  else (68,78,3)

private def Sample.replies (x : Sample) : List Host.Reply :=
  let prefixRows : List Host.Reply :=
    [⟨4,[65,0,67,255]⟩,⟨4,[69,78,86,10]⟩,⟨12345,[]⟩,⟨x.first,[]⟩,⟨x.sleep,[]⟩,⟨x.second,[]⟩]
  let disk : List Host.Reply := [⟨23,[]⟩,⟨1,[]⟩,⟨1,[x.byte]⟩,⟨0,[]⟩]
  prefixRows ++ (if x.openFile then disk else []) ++ [⟨319,[]⟩]

private def Sample.tape (x : Sample) : HostLive.Machine.Tape obs := fun i a =>
  let r := x.replies[i]?.getD ⟨-4094,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def loadCore (root : String) : IO Program := do
  let bs := (← IO.FS.readBinFile (System.FilePath.mk root / "files.json")).data.toList
  let some p := Raw.decodeAll bs | fail "decode Files"
  unless p.package == "files" && p.entry == some 7 do fail "wrong release"
  return p

private def absolute (p : Program) (deadline : Nat) (bad := false) : IO Program := do
  let some f := p.fns[7]? | fail "main"
  let some body := f.body | fail "main body"
  let some g := p.fns[12]? | fail "sleep"
  let [arg] := g.locals | fail "sleep parameter"
  let h := {g with
    name := ⟨"@builtin","os_sleep_until"⟩,intrinsic := some (.Host .SleepUntil),
    locals := [{arg with ty := .Int .U64}]}
  unless HostSignatures.accepts .Sleep g && HostSignatures.accepts .SleepUntil h do
    fail "sleep declaration"
  let sleep : StmtKind := .Call (some 10) (.Fn 12)
    [.Value (.Const (.Int (toString deadline) (if bad then .U32 else .U64)))] []
  let code := body.map fun s => if s.site == 21 then {s with kind := sleep} else s
  let q := {p with fns := (p.fns.set 12 h).set 7 {f with body := some code}}
  let some (size,w) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "updated Core"
  let some r := Raw.decodeAll ((List.range size).map fun i => (w >>> (8*i)).toUInt8) |
    fail "decode absolute deadline"
  return r

private def boot (f : Func) (s : Store) (b : Raw.Budget) (x : Sample) : Memory :=
  ⟨Calls.boot f 7 s b,Effects.World.finite [some 51],x.tape⟩

private def ordinary (p : Program) (f : Func) (s : Store) (x : Sample) : IO Outcome := do
  let (steps,n,depth) := x.limits
  let b : Raw.Budget := ⟨steps,depth⟩
  let some q := Raw.beginAt Raw.machine p 7 | fail "entry control"
  let .success out := drive Raw.machine eng p f b n q (boot f s b x) |
    fail s!"host {x.first}/{x.second}/{x.sleep}/{x.deadline}"
  let mem := out.memory
  let locals := mem.calls.live.store.locals
  let expected : List Makoto.S1.Effect := [.env,.env,.time,.time,.time,.time,.fs,.fs,.fs,.fs]
  unless mem.world.history == expected.take (x.replies.length-1) &&
      (mem.tape 0 sentinel).val.status == 319 && out.state.ticks == steps &&
      out.value == x.result && out.choices.length == n &&
      locals[8]? == some (number x.first .I64) && locals[10]? == some (number x.sleep .I64) &&
      locals[12]? == some (number x.second .I64) do fail "host branch or response"
  return out

private def snapshot (m : Memory) :=
  let act := fun (a : Calls.Act) =>
    (a.fid,a.views,a.back,a.dst,a.store.locals,a.store.retired,a.store.tickets)
  let c := m.calls
  let w := m.world
  ((act c.live,c.saved.map act,c.room,c.input 0),
    (w.cursor,w.stdout,w.stderr,w.history,w.input 0),(m.tape 0 sentinel).val.status)

private def advice (a : Raw.Advice) :=
  (a.condition,a.arm,a.valid,a.failed,a.moreTasks,a.switches,a.folded)

private def Sample.delay (x : Sample) := x.deadline.getD 5
private def Sample.awake (x : Sample) :=
  if x.deadline.isSome then max x.first.toNat x.delay else x.first.toNat+5
private def Sample.now (x : Sample) := max x.awake x.second.toNat

private def terminal {C : Type} (s : Network.System C Raw.Full.Value) (seed : Seed)
    (x : Sample) (v : Raw.Full.Value) : Bool :=
  let t := s.pool
  match t.stop,t.log with
  | .returned actual,[(1,.data second),(1,.data sleep),(1,.data first)] =>
    actual == v && second == number x.second .I64 && first == number x.first .I64 &&
    sleep == number x.sleep .I64 && t.seed == seed && t.spent == x.limits.1 &&
    t.now == x.now && t.current.id == 1 && t.rest.isEmpty && t.next == 2 &&
    t.locks.isEmpty && t.newCell == 1 && (s.stack 1).isNone
  | _,_ => false

private def tryClock {C : Type} (cur : Raw.Cursor C) (p : Program) (f : Func) (s : Store)
    (x : Sample) (b : Raw.Budget) (n : Nat) (seed : Seed) (c := codes) :=
  Typed.Clock.play cur p f b c unit n (Network.initial cur p 7 seed) (boot f s b x)

private def probe {C : Type} (cur : Raw.Cursor C) (p : Program) (f : Func) (s : Store)
    (x : Sample) (out : Outcome) (seed : Seed) : IO Unit := do
  let (steps,n,depth) := x.limits
  let b : Raw.Budget := ⟨steps,depth⟩
  let tag := s!"{x.first}/{x.sleep}/{x.second}/{x.deadline}"
  let check := fun c => tryClock cur p f s x b n seed c
  let played := check codes
  if x.sleep != 0 || x.deadline == some never then
    unless played.isNone do fail s!"{tag} accepted impossible wake"
    return
  let some t := played | fail s!"{tag} rejected allowed path"
  unless (check {codes with ok := number 0 .U8}).isNone &&
      (check {codes with ok := number 1 .I64}).isNone do fail s!"{tag} mismatched wake"
  unless (tryClock cur p f s x b (n-1) seed).isNone &&
      (tryClock cur p f s x {b with steps := steps-1} n seed).isNone do
    fail s!"{tag} short budget"
  let start := Network.initial cur p 7 seed
  let run := Network.run cur p b codes start
  unless t.answers.map (fun a => advice a.localStep) == out.choices.map advice &&
      snapshot t.data == snapshot out.memory && t.history.map snapshot == out.history.map snapshot &&
      terminal t.state seed x x.result && terminal (run t.answers) seed x x.result do
    fail s!"{tag} scheduler, replies or store history"
  let mut z := start
  let mut seen := 0
  let mut expected := 0
  for (a,k) in t.answers.zipIdx do
    let some q := z.stack 1 | fail s!"{tag} missing control"
    let op := Network.command cur p q
    let event := Raw.step cur p b (advise z.pool a op) q
    match op with
    | .steady =>
      unless seen == 0 || seen == 2 do fail s!"{tag} unexpected clock"
      let status := if seen == 0 then x.first else x.second
      unless a.arg == status.toNat && a.value == number status .I64 &&
          event.status == .running do fail s!"{tag} lost signed sample"
      expected := max expected status.toNat
      seen := seen+1
    | .sleep rel =>
      unless seen == 1 && rel == x.deadline.isNone && a.arg == x.delay &&
          a.value == codes.ok && event.status == .switched do fail s!"{tag} sleep argument"
      expected := x.awake
      seen := seen+1
    | .ordinary =>
      unless a.value == (if k+1 == n then x.result else unit) do fail s!"{tag} premature value"
    | _ => fail s!"{tag} unexpected task operation"
    z := Network.tick cur p b codes z a
    unless z.pool.now == expected && z.pool.log.length == seen &&
        z.pool.current.wait == .ready && z.pool.rest.isEmpty do fail s!"{tag} prefix {k}"
  unless terminal z seed x x.result do fail s!"{tag} tick replay"
  let some last := t.answers.getLast? | fail "empty stream"
  let forged := number 99 .U8
  let bad := run (t.answers.dropLast ++ [{last with value := forged}])
  unless terminal bad seed x forged && !terminal bad seed x x.result do fail "forged result"

private def exercise (p : Program) (x : Sample) : IO Unit := do
  let some f := p.fns[7]? | fail "main"
  let some s := Calls.prepare p f [] | fail "store"
  let out ← ordinary p f s x
  for seed in [0,197] do
    probe Raw.machine p f s x out seed
    probe Raw.source p f s x out seed

private def reject (p : Program) : IO Unit := do
  let some f := p.fns[7]? | fail "main"
  let some s := Calls.prepare p f [] | fail "store"
  let some q := Raw.beginAt Raw.machine p 7 | fail "entry"
  let x : Sample := {first := 90,second := 95}
  let b : Raw.Budget := ⟨100,3⟩
  let .rejected .invalid .. := drive Raw.machine eng p f b 200 q (boot f s b x) |
    fail "typed driver accepted malformed width"
  unless (tryClock Raw.machine p f s x b 200 197).isNone &&
      (tryClock Raw.source p f s x b 200 197).isNone do fail "played malformed width"

private def cases : List Sample := [
  {first := 90,second := 95},
  {first := 90,second := 91,byte := 39},
  {first := 10,second := 900},
  {first := 200,second := 3},
  {first := 200,second := 200},
  {first := -2,second := 18},
  {first := 9223372036854775807,second := 1},
  {first := 45,second := -4095},
  {first := -1,second := -1},
  {first := 80,second := 91,sleep := -13}]

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let p ← loadCore root
  unless !Typed.noTimers p do fail "accepted as timer-free"
  for x in cases do exercise p x
  for d in [0,99,never-1,never] do
    let q ← absolute p d
    exercise q {first := 80,second := 90,deadline := some d}
  reject (← absolute p 99 true)
  let some f := p.fns[7]? | fail "missing entry"
  reject {p with fns := p.fns.set 7 {f with ret := .Int .U32}}
  IO.println "48 typed Files clock runs matched all host histories and scheduler logs."
  IO.println "Eight incompatible wakes, 96 code mismatches and 96 short budgets rejected."
  IO.println "Two malformed widths rejected, 48 forged final results distinguished."
