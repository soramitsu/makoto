import HostProjectedCursorPackage

/-! Check both cursors at each recorded index and every smaller driver
    fuel on the original fixed boot memory. Include a program with a
    timer declaration, for which the global locality test is false. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α := throw (IO.userError why)
private def obs : HostBox.Obs := fun _ _ => []
private abbrev Mem := HostBox.Memory obs
private abbrev TraceAnswer := Raw.Full.Answer Window Mem Full.Value

private def replies : String → List Host.Reply
  | "gate" => [⟨0,[251]⟩]
  | "files" => [⟨4,[65,0,67,255]⟩,⟨4,[69,78,86,10]⟩,
      ⟨10112,[]⟩,⟨119,[]⟩,⟨0,[]⟩,⟨123,[]⟩,⟨21,[]⟩,⟨1,[]⟩,⟨1,[37]⟩,⟨0,[]⟩]
  | _ => []

private def tape (name : String) : HostLive.Machine.Tape obs := fun i a =>
  let r := (replies name)[i]?.getD ⟨-4094,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩ else Host.fallback obs a.call a.initial

private def agrees (a b : Advice) : Bool :=
  a.condition == b.condition && a.arm == b.arm && a.valid == b.valid &&
  a.failed == b.failed && a.moreTasks == b.moreTasks && a.switches == b.switches &&
  a.folded == b.folded

private def memory (a b : Mem) :=
  a.next == b.next && a.stock.length == b.stock.length &&
  a.host.calls.live.fid == b.host.calls.live.fid &&
  a.host.calls.live.store.locals == b.host.calls.live.store.locals &&
  a.host.calls.saved.length == b.host.calls.saved.length &&
  a.host.world.history == b.host.world.history && a.host.world.stdout == b.host.world.stdout

private def controls (c : Config Window) (z : Config Block) :=
  c.live.fid == z.live.fid && c.ticks == z.ticks &&
  c.live.stack.length == z.live.stack.length &&
  place machine c.live.stack == place source z.live.stack &&
  c.saved.map (·.fid) == z.saved.map (·.fid)

private def inspect (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (q : Config Window) (u : Config Block) (s : Mem) (out : TraceAnswer) : Bool := Id.run do
  let eng := HostReserve.engine obs a.oracle
  let n := out.choices.length
  if n == 0 || n != out.history.length || n > a.fuel then return false
  for i in [0:n] do
    let (.running,c) := run machine p a.budget q (out.choices.take i) | return false
    let (.running,z) := run source p a.budget u (out.choices.take i) | return false
    let some prev := (s::out.history)[i]? | return false
    let some next := out.history[i]? | return false
    let some choice := out.choices[i]? | return false
    let .ok d := effectAt machine eng p f prev c.live.stack | return false
    let .ok e := effectAt source eng p f prev z.live.stack | return false
    let x := step machine p a.budget choice c
    let y := step source p a.budget choice z
    unless controls c z && controls x.state y.state && x.mark == y.mark &&
        agrees choice d.advice && agrees choice e.advice && memory next d.data &&
        memory next e.data && d.result == e.result && x.status == y.status do return false
    if i+1 == n then
      unless x.status == .returned && d.result == some out.value &&
          controls out.state y.state && memory next out.memory do return false
    else if x.status != .running || d.result.isSome then return false
    let .rejected .limit site ticks := drive machine eng p f a.budget i q s | return false
    let .rejected .limit other time := drive source eng p f a.budget i u s | return false
    unless site == place machine c.live.stack && site == other &&
      ticks == c.ticks && time == ticks do return false
  for k in [n,n+1,a.fuel] do
    let .success x := drive machine eng p f a.budget k q s | return false
    let .success y := drive source eng p f a.budget k u s | return false
    unless x.value == out.value && y.value == out.value && x.choices.length == n &&
        y.choices.length == n && memory x.memory out.memory && memory y.memory out.memory &&
        controls out.state y.state do return false
  return true

private def trial (dir name : String) (i : Nat) (args : List Full.Value) : IO Nat := do
  let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
  let some p := decodeAll bs | fail s!"{name} decode"
  let some f := p.fns[i]? | fail "function"
  let some q := beginAt machine p i | fail "machine"
  let some u := beginAt source p i | fail "source"
  let some store := Calls.prepare p f args | fail s!"{name} prepare"
  let a : HostBox.Request obs :=
    ⟨i,args,⟨4096,64⟩,4096,fun _ => true,17,tape name,
      Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.enter p a | fail s!"{name} execute"
  if name == "files" && (out.choices.length != 78 || out.value != number 0 .U8) then
    fail "timer and file path"
  let check := inspect p f a q u (HostBox.start a f store)
  unless check out do fail s!"{name} trace"
  let some h := out.history[0]? | fail "history"
  let some first := out.choices[0]? | fail "advice"
  if check {out with history := out.history.set 0 {h with next := h.next+1}} ||
     check {out with choices := out.choices.set 0 {first with failed := !first.failed}} ||
     check {out with choices := out.choices.dropLast} ||
     check {out with state := {out.state with ticks := out.state.ticks+1}} then
    fail s!"{name} accepted changed trace"
  let .rejected .limit 0 0 := HostReserve.enter p {a with budget := ⟨4096,0⟩} | fail "depth"
  let .rejected .limit _ _ := HostReserve.enter p {a with budget := ⟨0,64⟩} | fail "steps"
  if name == "files" && Cooperative.Network.Typed.noTimers p then fail "timer control"
  IO.println s!"{name} {i} checked {out.choices.length} cuts."
  (← IO.getStdout).flush
  return out.choices.length

def main (args : List String) : IO Unit := do
  let [dir] := args | fail "inputs directory"
  let codec ← trial dir "codec" 10 [number 65535 .U16]
  let gate ← trial dir "gate" 6 []
  let files ← trial dir "files" 7 []
  let echo ← trial dir "echo" 17 [.node .array [number 52 .U8,number 52 .U8,number 51 .U8]]
  IO.println s!"Both cursors agreed at {codec+gate+files+echo} cuts. Rejected 16 edits and 8 budget limits."
