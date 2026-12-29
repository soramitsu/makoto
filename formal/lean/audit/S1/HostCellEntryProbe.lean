import HostCellEntryStreams
import HostCellEntryDecisions
import TaskSelectionExample

open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (grant inputsAt)

set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Constructor entry " ++ msg))

private def staged (p : Schema.Program) (o : Heap.Oracle)
    (replies := inputsAt 1) : IO Unit := do
  let a := Entry.Transcript.input o replies
  let some f := p.fns[10]? | bad "function"
  let some c := Raw.beginAt Raw.machine p 10 | bad "initial control"
  let some t := Calls.prepare p f [] | bad "arguments"
  let bound := HostReserve.VC.Bound.threshold a.budget
  unless bound == 644 do bad "control rank"
  for fuel in [0,1,16,31] do
    let short := Entry.refuel a fuel
    if (Entry.enter p short).isSome then bad "premature handoff"
    let .rejected .limit .. := HostReserve.enter p short | bad "short result"
  for fuel in [32,33,bound,bound+1] do
    let longer := Entry.refuel a fuel
    let some q := Entry.enter p longer | bad "missing handoff"
    unless q.data.next == 0 && q.data.stock.length == fuel &&
        q.ctrl.ticks == 28 && q.data.host.world.history.length == 3 &&
        Raw.Full.place Raw.machine q.ctrl.live.stack == 12 do bad "changed stock or state"
  let mut phase := Entry.origin a f c t
  for _ in [:32] do
    let .core (n+1) z u := phase | bad "early handoff"
    phase := Entry.liftHop a n (Entry.one p f a z u)
  let .jobs (.running r) := phase | bad "late handoff"
  let service := Mutex.Accept.Race.system p a.tape o
  let setup := Constructor.Echo.run p o {service with dispatch := fun _ => .fault .invalid}
  let mut table := r
  for n in [:6] do
    let some (.live 10 q) := table.tasks.read 1 | bad "setup parent"
    if (Tasks.Selection.select setup table 2 {grant := true}).isSome then bad "absent task"
    if !o 0 && n == 2 || o 0 && !o 1 && n == 5 then
      let .ret v := setup.dispatch q | bad "denial"
      unless v == number 2 .U8 do bad "status"
      let moves : List (Tasks.Selection.Terminal.Decision Raw.Full.Value Raw.Full.Fault) :=
        List.replicate (n+1) (1,.normal {grant := true})
      let play := Tasks.Selection.Terminal.play setup (.running r)
      let some (.exit resultCode) := play moves | bad "lost exit"
      unless resultCode == v do bad "changed status"
      if (play (moves ++ [(1,.normal {})])).isSome then bad "ran after exit"
      if (play ((2,.normal {}) :: moves)).isSome then bad "absent worker ran"
      let some cleaned := Mutex.Lifetime.Retire.finish p id table | bad "cleanup"
      unless cleaned.after.refs.isEmpty && cleaned.after.cells.isEmpty &&
          cleaned.after.data.store.retired == (if o 0 then [1] else []) do bad "retired cells"
      return
    let some next := Tasks.Selection.select setup table 1 {grant := true} | bad "stalled setup"
    if n % 3 < 2 then
      let some (.live 10 after) := next.tasks.read 1 | bad "lost parent"
      for rate in [0,3] do
        let price := Entry.Dispatch.Rules.price a.budget (fun i => if i == 10 then rate else 0)
        let stale := {after with ctrl := {after.ctrl with ticks := q.ctrl.ticks}}
        unless price after + rate + 1 == price q do bad "task cost"
        if price stale < price q then bad "uncharged transition"
    table := next
  unless o 0 && o 1 && table.cells.next == 3 do bad "switch"
  for _ in [:7] do
    let some (.live 10 q) := table.tasks.read 1 | bad "service parent"
    match service.dispatch q with
    | .fault .limit => return
    | _ =>
      let some next := Tasks.Selection.select service table 1 {grant := true} | bad "stalled service"
      table := next
  bad "missing limit"

open Entry.Transcript
open HostReserve.VC.Package.Echo.Parent (emptyObs)

private def changed (fd : Int) : Machine.Tape emptyObs := fun n site =>
  if (n < 2 ∧ site.call.op = .envGet) ∨ (n = 2 ∧ site.call.op = .listen) then
    inputsAt fd n site
  else inputsAt 77 3 site

private def listeners (p : Schema.Program) : IO Unit := do
  for fd in [-4095,-2,-1,1,123,9223372036854775807] do
    let a := trial fd
    let some x := capture p a | bad "missing transcript"
    unless approved fd x do bad "unreviewed response"
    if approved (fd+1) x then bad "changed descriptor"
    let [_,_,(site,_)] := x.log | bad "host calls"
    for o in [grant,fun _ => false] do
      for i in [0,17] do
        let fuel := turns fd + (if i == 0 then 0 else 7)
        let short := adjust a (changed fd) o i (turns fd - 1)
        let .rejected .limit .. := HostReserve.enter p short | bad "early return"
        if (Entry.enter p short).isSome then bad "early transfer"
        let u := adjust a (changed fd) o i fuel
        let mut final := x.memory
        if fd < 0 then
          if (Entry.enter p u).isSome then bad "failed listener transferred"
          let .success out := HostReserve.enter p u | bad "missing return"
          unless out.value == number 1 .U8 && out.state.ticks == 27 do bad "return"
          final := out.memory
        else
          let some q := Entry.enter p u | bad "missing transfer"
          let .rejected .invalid 12 29 := HostReserve.enter p u | bad "ordinary stop"
          unless q.ctrl.ticks == 28 do bad "transfer"
          final := q.data
        unless final.next == i && final.stock.length == fuel &&
            final.host.world.history.length == 3 && (final.host.tape 0 site).val.status == 77 do
          bad "changed unused input"
  for fd in [-4096,0,9223372036854775808] do
    let some x := capture p (trial fd) | bad "missing fallback"
    if approved fd x then bad "accepted fallback"
  IO.println "Listener replay checked 6 transcripts, 24 short limits, 12 returns and 12 handoffs."

private def pairedLimits (p : Schema.Program) : IO Unit := do
  for fd in [-1,1] do
    let a := trial fd
    let fuel := turns fd
    let budget := allowance fd
    for n in [0,fuel - 1,fuel,fuel + 5] do
      for m in [0,budget - 1,budget,65] do
        let u := Entry.recap (adjust a (changed fd) grant 7 n) m
        let handoff := Entry.enter p u
        let out := HostReserve.enter p u
        let route := Entry.Dispatch.start p u
        if n < fuel || m < budget then
          if handoff.isSome then bad "underrun transferred"
          let .rejected .limit j ticks := out | bad "missing dual limit"
          let .ordinary (.rejected .limit site time) := route | bad "limit route"
          unless site == j && time == ticks do bad "changed limit"
        else if fd < 0 then
          if handoff.isSome then bad "early exit transferred"
          let .success answer := out | bad "failed listener result"
          let .ordinary (.success ans) := route | bad "return route"
          unless ans.state.ticks == 27 && ans.value == number 1 .U8 &&
              ans.choices.length == 29 && ans.history.length == 29 &&
              ans.memory.host.world.history.length == 3 do bad "changed return"
          unless answer.state.ticks == 27 && answer.value == number 1 .U8 do bad "early exit"
        else
          let some q := handoff | bad "lost sufficient budget"
          let .handoff z := route | bad "handoff route"
          unless z.data.next == 7 && z.data.stock.length == n && z.ctrl.ticks == 28 &&
              z.data.host.world.history.length == 3 && Raw.Full.place Raw.machine z.ctrl.live.stack == 12 do
            bad "changed transfer"
          let .rejected .invalid 12 29 := out | bad "refusal at boundary"
          unless q.data.next == 7 && q.data.stock.length == n && q.ctrl.ticks == 28 do
            bad "boundary state"
  IO.println "Startup limits checked 32 budget pairs with 24 limits, 4 returns and 4 handoffs."

private def refusals (p : Schema.Program) : IO Unit := do
  let a := Entry.original grant
  let .ordinary (.rejected .limit 0 0) := Entry.Dispatch.start p {a with budget := ⟨64,0⟩}
    | bad "zero depth"
  for v in [{a with fid := p.fns.length},{a with args := [number 0 .U8]}] do
    let .ordinary (.rejected .invalid 0 0) := Entry.Dispatch.start p v | bad "bad request"
  let some g := p.fns[24]? | bad "missing callee"
  for h in [{g with body := some []},{g with intrinsic := none}] do
    let changed := {p with fns := p.fns.set 24 h}
    let .rejected why j ticks := HostReserve.enter changed a | bad "changed result"
    let .ordinary (.rejected err k time) := Entry.Dispatch.start changed a | bad "changed route"
    unless why == err && j == k && time == ticks do bad "changed refusal"
  IO.println "Combined entry checked 32 routes and 5 ordinary refusals."

private def alternate (status : Int) : Machine.Tape emptyObs := fun n site =>
  if n < 2 ∧ site.call.op = .listen then inputsAt status 3 site else inputsAt 1 n site

private def histories (bs : List UInt8) : IO Unit := do
  let some (p,_,x) := inspected bs | bad "scheduled transcript"
  let [_,_,(site,_)] := x.log | bad "request count"
  for status in [77,88] do
    let rs := alternate status
    unless (rs 0 site).val.status == status && (inputsAt 1 0 site).val.status != status &&
        (unused rs x.log 0 site).val.status == 1 do bad "unused reply"
    for k in [:4] do
      let o := fun i : Nat => if i == 0 then k % 2 == 1 else decide (k ≥ 2)
      staged p o rs
    let early := input grant (inputsAt (-status))
    if (Entry.enter p early).isSome then bad "failed listen handed off"
    let other := input grant (fun n a =>
      if n < 3 then inputsAt 1 n a else inputsAt status n a)
    let some q := Entry.enter p other | bad "missing alternate handoff"
    unless (q.data.host.tape 0 site).val.status == status do bad "lost unconsumed tape"
  IO.println "Matching listener histories completed 8 schedules. Refused 2 changed replies and detected 2 changed suffixes."

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_) := Entry.qualify bs | bad "program"
  for o in [grant, fun _ => false] do
    for i in [0,17] do
      for steps in [29,64] do
        let a := {Entry.original o with budget := ⟨steps,3⟩,fuel := 32,next := i}
        let some q := Entry.enter p a | bad "missed constructor"
        unless q.data.next == i && q.data.stock.length == 32 &&
            q.ctrl.ticks == 28 && q.data.host.world.history.length == 3 &&
            Raw.Full.place Raw.machine q.ctrl.live.stack == 12 &&
            q.ctrl.saved.length == q.data.host.calls.saved.length do bad "changed handoff"
        let .rejected .invalid 12 29 := HostReserve.enter p a | bad "ordinary result"
  let a := Entry.original grant
  for v in [{a with fuel := 31},{a with budget := ⟨28,3⟩},{a with budget := ⟨64,0⟩},
      {a with tape := inputsAt (-1)},{a with fid := p.fns.length},
      {a with args := [number 0 .U8]}] do
    if (Entry.enter p v).isSome then bad "spurious constructor"
  let some g := p.fns[24]? | bad "callee"
  for h in [{g with body := some []},{g with intrinsic := none}] do
    if (Entry.enter {p with fns := p.fns.set 24 h} a).isSome then bad "changed constructor"
  IO.println "Constructor entry: 8 handoffs, 8 ordinary refusals and 8 rejected changes."
  for k in [:4] do
    staged p (fun i => if i == 0 then k % 2 == 1 else decide (k ≥ 2))
  IO.println "Staged entry checked 4 schedules, including 3 clean exits and 1 resource limit."
  IO.println "Constructor fuel checked 16 short limits and 16 handoffs at or beyond 32."
  listeners p
  pairedLimits p
  refusals p
  IO.println "Task costs checked 12 constructor and publication steps at 2 rates, with 24 stale ticks rejected."
  unless Tasks.Selection.Terminal.Example.check do bad "scheduler model"
  IO.println "Scheduler replay checked 3 Echo exits, 6 model outcomes and 12 disabled traces."
  histories bs
