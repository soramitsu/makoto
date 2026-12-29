import HostFilesMainRows
import HostReadyInputs

/-! Run the actual Files entry with admitted replies. Replay the choices
    against raw control and inspect the five output events at their calls,
    including the two byte arrays before and after buffer replacement. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def obs : Machine.Obs := fun _ _ => []
private def command : Host.Bytes := [65,0,67,255]
private def environment : Host.Bytes := [69,78,86,10]
private def key : Host.Bytes := [77,65,75,79,84,79,95,84,69,83,84]

private structure Case where
  arg : Int := 4
  env : Int := 4
  unix : Int := 12345
  first : Int := 90
  sleep : Int := 0
  second : Int := 95
  handle : Int := 23
  write : Int := 1
  read : Int := 1
  close : Int := 0
  byte : Fin 256 := 37

private def Case.files (x : Case) : Bool :=
  x.arg == 4 && x.env == 4 && x.first >= 0 && x.sleep == 0 && x.second > x.first

private def Case.helper (x : Case) : Bool :=
  x.files && x.handle > 0 && x.write == 1 && x.read == 1 && x.close == 0

private def Case.result (x : Case) : Int :=
  if x.arg != 4 then 3 else if x.env != 4 then 4 else if !x.files then 5
  else if x.handle < 0 then 1 else if x.helper && x.byte == 37 then 0 else 2

private def Case.replies (x : Case) : List Host.Reply :=
  let file := if !x.files then [] else
    Host.Reply.mk x.handle [] :: (if x.handle < 0 then [] else
      [⟨x.write,[]⟩,⟨x.read,[x.byte]⟩,⟨x.close,[]⟩])
  let time := if x.env != 4 then [] else
    [Host.Reply.mk x.unix [],⟨x.first,[]⟩,⟨x.sleep,[]⟩,⟨x.second,[]⟩] ++ file
  ⟨x.arg,command⟩ :: (if x.arg != 4 then [] else ⟨x.env,environment⟩ :: time)

private def tape (x : Case) : Machine.Tape obs := fun i a =>
  let r := x.replies[i]?.getD ⟨-1,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def request (x : Case) (a : HostLive.Site) (i : Nat) : Bool :=
  let h := Actual.scalar .I64 x.handle
  let one := Actual.scalar .Usize 1
  match i with
  | 0 => a.op == .Arg && a.actuals == [one,.buffer 0 [0,0,0,0]]
  | 1 => a.op == .EnvGet && a.actuals == [.shared key,.buffer 0 command]
  | 2 => a.op == .UnixMs && a.actuals.isEmpty
  | 3 | 5 => a.op == .SteadyMs && a.actuals.isEmpty
  | 4 => a.op == .Sleep && a.actuals == [.scalar .U32 5]
  | 6 => a.op == .Temporary && a.actuals.isEmpty
  | 7 => a.op == .Write && a.actuals == [h,.shared [1,37,3],one,one]
  | 8 => a.op == .ReadAt && a.actuals == [h,.buffer 4 [7,7,7],one,one,.scalar .Usize 0]
  | 9 => a.op == .Close && a.actuals == [h]
  | _ => false

private def inspectReply (p : Schema.Program) (x : Case) (i : Nat)
    (k : StmtKind) (s t : Machine.Memory obs) : IO Unit := do
  let some (_,a) := Machine.check p s.calls k | failCase "host preparation"
  let some r := x.replies[i]? | failCase "unexpected host call"
  let actual := (s.tape 0 a).val
  unless request x a i && decide (Host.Admitted obs a.call a.initial r) &&
      r.status == actual.status && r.written == actual.written &&
      t.calls.live.store.locals[a.dst]? == some (number r.status .I64) do failCase s!"request {i}"
  let bad := Host.Reply.mk r.status (0::r.written)
  if (HostLive.finish obs s.calls.live.store s.world a bad).isSome then failCase "wrong write width"

private def output (x : Case) (site : Nat) : Sum (List Nat) (Schema.Ty × Full.Value) → Bool
  | .inl bs =>
    match site with
    | 7 => bs == command.map Fin.val
    | 14 => bs == environment.map Fin.val
    | 15 | 18 => bs == [10]
    | _ => false
  | .inr (ty,v) => site == 17 && decide (ty = .Int .I64) && v == number x.unix .I64

private def inspect (p : Schema.Program) (x : Case) (b : Budget) (c : Config Window)
    (initial : Machine.Memory obs) (out : Full.Answer Window (Machine.Memory obs) Full.Value) : IO Unit := do
  let mut z := c
  let mut s := initial
  let mut replies := 0
  let mut events := []
  for advice in out.choices, t in out.history do
    unless z.live.fid == s.calls.live.fid && z.saved.length == s.calls.saved.length do
      failCase "activation mismatch"
    if let .block w :: _ := z.live.stack then
      if let some (instr,_) := machine.fetch w then
        if Machine.marked p instr.kind then
          inspectReply p x replies instr.kind s t
          replies := replies + 1
        if let StmtKind.Call none (.Fn i) args ghosts := instr.kind then
          let some printed := Calls.printSite p none i args ghosts | failCase "console site"
          let some event := printed.event s.calls.live.store | failCase "console event"
          unless z.live.fid == 7 && output x instr.site event do failCase "printed argument"
          events := events ++ [instr.site]
    z := (Raw.step machine p b advice z).state
    s := t
  let prints := if x.arg != 4 then [] else if x.env != 4 then [7] else [7,14,15,17,18]
  unless replies == x.replies.length && events == prints && z.ticks == out.state.ticks do
    failCase "wrong request or event history"

/-- Steps, fuel, depth and the last return site. -/
private def Case.budget (x : Case) : Nat × Nat × Nat × Nat :=
  if x.arg != 4 then (7,7,1,6)
  else if x.env != 4 then (13,14,1,13)
  else if x.first < 0 then (31,35,1,36)
  else if x.sleep != 0 then (32,36,1,36)
  else if x.second ≤ x.first then (33,37,1,36)
  else if x.handle < 0 then (40,45,2,38)
  else if x.write != 1 then (61,71,2,38)
  else if x.read != 1 then (62,72,2,38)
  else if x.close != 0 then (63,73,2,38)
  else (68,78,3,38)

private def runCase (p : Schema.Program) (f : Func) (x : Case) (index : Nat) : IO Unit := do
  let some s := Calls.prepare p f [] | failCase "arguments"
  let some c := Raw.beginAt machine p 7 | failCase "entry"
  let initial := fun b => Machine.Memory.mk (Calls.boot f 7 s b) (Effects.World.finite []) (tape x)
  let run := fun (steps fuel depth : Nat) =>
    let b : Budget := ⟨steps,depth⟩
    drive machine (Machine.engine obs) p f b fuel c (initial b)
  let (steps,fuel,depth,site) := x.budget
  let .success out := run steps fuel depth | failCase s!"exact budget at {index}"
  let mem := out.memory.calls
  let history := ([.env,.env,.time,.time,.time,.time,.fs,.fs,.fs,.fs] : List Makoto.S1.Effect).take x.replies.length
  unless out.value == number x.result .U8 && mem.live.fid == 7 && mem.saved.isEmpty &&
      out.memory.world.history == history && out.choices.length == fuel &&
      out.history.length == fuel && out.state.ticks == steps && Calls.finish p mem out.value do
    failCase s!"final result at {index}"
  inspect p x ⟨steps,depth⟩ c (initial ⟨steps,depth⟩) out
  let nested := out.history.find? (·.calls.live.fid == 5)
  unless (out.history.any (·.calls.live.fid == 6)) == x.files && nested.isSome == x.helper do
    failCase "wrong call path"
  if let some child := nested then
    unless child.calls.live.store.locals[0]? == some (number x.byte.val .U8) &&
        child.calls.saved.map (·.fid) == [6,7] do failCase "nested argument"
    let .rejected .limit 30 61 := run steps fuel 2 | failCase "helper depth"
  if x.files then
    let .rejected .limit 37 33 := run steps fuel 1 | failCase "files depth"
  let .rejected .limit i t := run (steps-1) fuel depth | failCase "short steps"
  let .rejected .limit j u := run steps (fuel-1) depth | failCase "short fuel"
  unless i == site && t == steps && j == site && u+1 == steps do failCase "budget boundary"

private def cases : List Case :=
  [{arg := -4095},{arg := 0},{arg := 3},{env := -1},{env := 0},{env := 5},
   {first := -2},{sleep := -4095},{second := -1},{second := 90},{second := 89},
   {handle := -4095},{write := 0},{read := -1},{close := -2},
   {byte := 0},{byte := 255},{unix := -9223372036854775808},{}]

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Files"
  let p ← program path
  unless FilesMainRows.verify p do failCase "entry or callees"
  let some f := p.fns[7]? | failCase "main slot"
  for (x,i) in cases.zipIdx do runCase p f x i
  let requests := (cases.flatMap Case.replies).length
  let nested := (cases.filter Case.files).length + (cases.filter Case.helper).length
  let events := (cases.map fun x => if x.arg != 4 then 0 else if x.env != 4 then 1 else 5).sum
  unless cases.length == 19 && requests == 116 && nested == 12 && events == 68 do
    failCase "coverage"
  IO.println (s!"Files main {cases.length} exact returns, {requests} host replies, {events} console events, " ++
    s!"{2 * cases.length} short budgets, {nested} depth limits and {requests} invalid writes rejected")
