import GateEntryResult

/-! Run the original entry through the window machine. A designated
    random request receives a nonzero byte. Earlier requests either
    fail or write a zero and a sentinel follows the accepted byte. -/
open Makoto.S1 Schema Raw.Full GateRaw HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def obs : Obs := fun _ _ => []

private def respond (v : Fin 256) (a : HostLive.Site) : {r : Host.Reply // Host.Admitted obs a.call a.initial r} :=
  if h : a.call.op = .random ∧ a.call.n = 1 ∧ a.initial.buf.length = 1 then
    ⟨⟨0,[v]⟩,by
      simp [Host.Admitted,Host.rangeOK,Host.bounds,h.1,h.2.1,h.2.2,Host.shape,Host.endpoints,
        Host.success,Host.Inside,Host.deterministic]
      decide⟩
  else Host.fallback obs a.call a.initial

private def replies (n : Nat) (v : Fin 256) : Machine.Tape obs := fun i a =>
  if i < n then
    if i % 2 = 0 then Host.fallback obs a.call a.initial else respond 0 a
  else if i = n then respond v a else respond 93 a

private def executeAt (p : Schema.Program) (i : Nat) (b : Raw.Budget) (fuel n : Nat) (v : Fin 256) : Option (Machine.Result Raw.Window obs) := do
  let some h := p.fns[i]? | none
  let some c := Raw.beginAt Raw.machine p i | none
  let some s := Calls.prepare p h [] | none
  let input : Machine.Memory obs :=
    ⟨Calls.boot h i s b,Effects.World.finite [some 9],replies n v⟩
  return drive Raw.machine (Machine.engine obs) p h b fuel c input

private def execute (p : Schema.Program) (b : Raw.Budget) (fuel n : Nat) (v : Fin 256) :
    Option (Machine.Result Raw.Window obs) := do
  let i ← p.entry
  executeAt p i b fuel n v

private def trial (p : Schema.Program) (n : Nat) (v : Fin 256) : Bool := Id.run do
  let some (.success ans) := execute p ⟨160,3⟩ 220 n v | return false
  let some (.success draw) := executeAt p 5 ⟨160,2⟩ 220 n v | return false
  let a := ans.memory.calls
  let d := draw.memory.calls
  let next := (draw.memory.tape 0 (GateLive.site [0])).val
  unless draw.value == number v.val .U8 && d.live.fid == 5 && d.saved.isEmpty &&
      d.live.store.inventory.isEmpty && draw.memory.world.history == ans.memory.world.history &&
      next.status == 0 && next.written == [93] && draw.state.saved.isEmpty do return false
  let r := (ans.memory.tape 0 (GateLive.site [0])).val
  return ans.value == number 0 .U8 && ans.memory.world.history == List.replicate (n+1) Effect.rand &&
    r.status == 0 && r.written == [93] && a.live.fid == 6 && a.saved.isEmpty &&
    a.live.store.locals == (Entry.finished v.val).locals && a.live.store.inventory.isEmpty &&
    ans.history.length == ans.choices.length && ans.state.saved.isEmpty

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected gate.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  unless Entry.verify bs do failCheck "unrecognized entry"
  let some p := Release.decode bs | failCheck "malformed Core"
  let some h := p.fns[6]? | failCheck "missing entry"
  let some msg := p.fns[3]? | failCheck "missing literal"
  let some nl := p.fns[4]? | failCheck "missing newline"
  let some code := h.body | failCheck "missing code"
  let some top := code[0]? | failCheck "missing call"
  let some cond := code[5]? | failCheck "missing choice"
  let .If op yes no := cond.kind | failCheck "missing branch"
  let swap := code.set 5 {cond with kind := .If op no yes}
  let call := code.set 0 {top with kind := .Call (some 1) (.Fn 5) [] []}
  for (i,f) in [(6,{h with body := some swap}), (6,{h with body := some call}),
      (6,{h with body := some (code.take 6)}), (6,{h with effects := []}),
      (6,{h with ret := .Bool}), (6,{h with mayDiverge := false}), (6,{h with locals := []}),
      (3,{msg with intrinsic := none}), (4,{nl with body := some []})] do
    if Entry.checkMain {p with fns := p.fns.set i f} then failCheck "changed declaration accepted"
  if Entry.checkMain {p with entry := some 5} || Entry.verify [] || Entry.verify (bs ++ [32]) then
    failCheck "wrong entry or malformed bytes accepted"
  for n in [0,4] do
    for i in List.finRange 255 do
      unless trial p n ⟨i.val+1,by omega⟩ do
        failCheck s!"bad return for {i.val+1} after {n} retries"
  let some (.rejected ..) := executeAt p 5 ⟨160,1⟩ 220 0 1 | failCheck "predicate depth skipped"
  for (b,fuel) in [(Raw.Budget.mk 160 2,220),(⟨0,3⟩,220),(⟨160,3⟩,1),(⟨160,3⟩,0)] do
    let some (.rejected ..) := execute p b fuel 0 1 | failCheck "accepted insufficient budget"
  for n in [0,1,2,16,64,256] do
    let some (.rejected .limit ..) := execute p ⟨10000,3⟩ n n 1 | failCheck "retry count skipped"
  for n in [0,1,2,4,8,16] do
    let some (.success out) := execute p ⟨1000,3⟩ 1000 n 255 | failCheck "missing complete run"
    let cost := out.state.ticks
    let fuel := out.choices.length
    let some (.success exactRun) := execute p ⟨cost,3⟩ fuel n 255 | failCheck "exact budget refused"
    unless exactRun.value == number 0 .U8 && exactRun.memory.world.history == List.replicate (n+1) Effect.rand do
      failCheck "different result at exact budget"
    for (steps,limit) in [(cost-1,fuel),(cost,fuel-1)] do
      let some (.rejected .limit ..) := execute p ⟨steps,3⟩ limit n 255 | failCheck "missed boundary"
  IO.println "gate: 510 paired entry and draw executions, 6 waiting prefixes, 18 budget boundaries, 5 resource refusals and 12 entry controls OK"
