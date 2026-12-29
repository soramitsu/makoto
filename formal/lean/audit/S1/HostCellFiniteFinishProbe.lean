import HostCellFiniteMeetingEarly

/-! Repeat the raw run with a single allowance set before entry.
    Feed the control machine only advice recovered from this execution. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxRecDepth 8192

private def follow (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) :
    Nat → Start → Option (List Raw.Advice)
  | 0,_ => some []
  | n+1,q => do
    let .ok d := effectAt Raw.machine (generic grant) p f q.data q.ctrl.live.stack | none
    let e := Raw.step Raw.machine p b d.advice q.ctrl
    let tail ← follow p f b n ⟨e.state,d.data,q.aux⟩
    return d.advice :: tail

def recording (p : Schema.Program) (f : Schema.Func) (s : Chain) (g : Start) (word : Int) :
    Option (Raw.Config Raw.Window × List Raw.Advice) := do
  let c ← Raw.beginAt Raw.machine p 10
  let m ← Calls.prepare p f []
  let initial := HostBox.start (Finite.input Finite.budget 256 grant) f m
  let collect := Finite.Trace.collect p grant f
  let v := s.success grant
  let q ← runPathAt Finite.budget p f [25,26] v
  let closed ← Finite.identify p Finite.scheduler q
  let (h,_,z) ← Finite.acceptOne p f q
  let (_,t) ← Detach.turn p (back z Detach.childId)
  let (r,_) ← Detach.shutdown p f t
  let u := Detach.resume p g word
  let tape := collect 91 c initial ++ Fuel.group ++ Fuel.group ++
    collect 2 v.ctrl v.data ++ [({} : Raw.Advice)] ++
    collect 8 closed.ctrl closed.data ++ collect 17 h.ctrl h.data ++
    List.replicate 5 ({} : Raw.Advice) ++ Fuel.toLimit Detach.childId ++
    Fuel.suffix Detach.childId ++ collect 10 t.ctrl t.data ++ collect 6 r.ctrl r.data ++
    [({} : Raw.Advice)] ++ collect (if word == 0 then 3 else 2) u.ctrl u.data
  return (c,tape)

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("finite return " ++ why))

private def dispatch (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := true} | failTest s!"task {i}"
  return t

private def discharge (p : Schema.Program) (f : Schema.Func) (b : Budget)
    (r : Mutex.Table) (q : Start) : IO Unit := do
  let pool := Finite.Joint.present r q
  for name in [id,fun i => 8 - i,fun i => 2^63 + i] do
    let some first := Finite.Joint.inspect name pool | failTest "ownership"
    let go := Finite.Joint.move p b f name
    let some a := go first | failTest "break"
    let some mid := go a | failTest "counter drop"
    let some lastMove := go mid | failTest "mutex drop"
    let some (stop,c,v) := Finite.Joint.execute p b f name pool | failTest "result"
    unless Ending.here a.parent.ctrl == some (.drop 74 17) &&
        Ending.here mid.parent.ctrl == some (.drop 75 12) &&
        Ending.here lastMove.parent.ctrl == some .success && v == number 0 .U8 &&
        c.ticks == b.steps && mid.cells.next == 3 && (mid.cells.read 1).isSome &&
        (mid.cells.read 2).isNone && mid.heap.refs == [name 1] &&
        mid.heap.data.store.retired == [name 2] && stop.heap.refs.isEmpty &&
        stop.heap.data.store.retired == [name 1,name 2] && stop.cells.next == 3 &&
        (stop.cells.read 1).isNone && (stop.cells.read 2).isNone do failTest "release order"
  if (Finite.Joint.execute p b f (fun _ => 7) pool).isSome then failTest "aliased owners"
  let wrong := setSlot (setSlot q.aux 12 (q.aux 17)) 17 (q.aux 12)
  if (Finite.Joint.execute p b f id (pool.resume 1 10 {q with aux := wrong})).isSome then
    failTest "swapped handles"
  if (Finite.Joint.execute p {b with steps := b.steps-1} f id pool).isSome then
    failTest "short cleanup"

private def meeting (p : Schema.Program) (f : Schema.Func) (r : Mutex.Table) (u : Start) :
    IO Unit := do
  let b := Park.Recheck.limit
  let codes := Park.codes (-125) (-110)
  for now in [0,Cooperative.never,Cooperative.never+1] do
    let turn := Meeting.turn p f b now codes
    for schedule in [[Meeting.Turn.worker,.parent],[.parent,.worker,.parent]] do
      let mut x := Meeting.start r u
      for task in schedule do
        if (Meeting.release p f id x).isSome then failTest "premature cleanup"
        let some next := turn x task | failTest "disabled task"
        if (turn next task).isSome then failTest "consecutive wake or return"
        x := next
      if (turn x .worker).isSome || (turn x .parent).isSome then failTest "extra turn"
      let some (.live 10 caller) := x.pool.tasks.read 1 | failTest "missing parent"
      let some (.done 14 value) := x.pool.tasks.read 2 | failTest "unfinished worker"
      unless x.status.id == 1 && x.status.wake.isNone && x.status.wait == .ready &&
          !x.status.permit && value == Raw.Full.unit && caller.ctrl.ticks == 129 &&
          (store caller).locals[48]? == some (number 0 .I64) do failTest "stale wake"
      let some (last,c,v) := Meeting.release p f id x | failTest "joint release"
      unless c.ticks == 138 && v == number 0 .U8 && (last.cells.read 1).isNone &&
          (last.cells.read 2).isNone && last.cells.next == 3 do failTest "cleanup after wake"
      let wrong := x.pool.replaceCell 2 (some ⟨.atomic,3,EchoCounter.word 0⟩)
      if (Meeting.release p f id {x with pool := wrong}).isSome then failTest "stale counter"
      if (Meeting.release p f id {x with pool := x.pool.replaceCell 2 none}).isSome then
        failTest "missing counter"

private def overlap (p : Schema.Program) (f : Schema.Func) (r : Mutex.Table) (u : Start)
    (left : Nat) : IO Unit := do
  for now in [0,Cooperative.never,Cooperative.never+1] do
    let turn := Meeting.turn p f Park.Recheck.limit now (Park.codes (-125) (-110))
    for pos in [:left+2] do
      let early := List.replicate pos Meeting.Turn.worker
      let rest := List.replicate (left+1-pos) Meeting.Turn.worker
      let order := early ++ [.parent] ++ rest ++ (if pos ≤ left then [.parent] else [])
      let mut x := Meeting.start r u
      for task in order do
        if (Meeting.release p f id x).isSome then failTest "release in worker prefix"
        let some next := turn x task | failTest "blocked during service"
        x := next
        if x.status.wait != .ready && (turn x .parent).isSome then failTest "premature wake"
      if order.length > left+3 || (turn x .worker).isSome || (turn x .parent).isSome then
        failTest "worker service bound"
      let some (last,c,v) := Meeting.release p f id x | failTest "post-service cleanup"
      unless c.ticks == 138 && v == number 0 .U8 && (last.cells.read 1).isNone &&
          (last.cells.read 2).isNone && last.cells.next == 3 do failTest "result after service"

private def retire (p : Schema.Program) (f : Schema.Func) (s : Chain)
    (direct a v q : Start) : IO Unit := do
  let m := Finite.full p f
  let mut start := s.firstPool
  for _ in [:7] do start ← dispatch m start 1
  for n in [:4] do
    let mut r := start
    for _ in [:n] do r ← dispatch m r 2
    if n == 3 then
      let after ← dispatch m r 1
      if (Finite.Joint.inspect id start).isSome then failTest "worker at entry"
      discharge p f Ending.enough after direct
    else
      r ← dispatch m r 1
      if n < 2 then overlap p f r a (2-n)
      for _ in [n:2] do r ← dispatch m r 2
      let some (.live 14 w) := r.tasks.read 2 | failTest "lost worker"
      if (Finite.Joint.inspect id r).isSome then failTest "running worker"
      let closed ← dispatch m r 2
      if n == 2 then
        discharge p f Ending.enough closed direct
      else
        meeting p f r a
        for order in [Park.Order.permitFirst,.parkFirst] do
          let some ⟨_,.returned resumed⟩ := Park.play p Park.Recheck.limit a w 0 (-125) (-110) order
            | failTest "missed wake"
          unless resumed.ctrl.ticks == 129 do failTest "wake tick"
        discharge p f Park.Recheck.limit (Park.Recheck.polledAgain p r v) q

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected Core"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some (p,f,s,_,_,g,u,last) := Ending.check bytes | failTest "check"
  let some (c,pre) := recording p f s g 1 | failTest "tape"
  let xs := pre ++ Ending.ops
  unless xs.length == 167 && last.ticks == 132 && Ending.returned p u do
    failTest "length or result"
  for steps in [132,133,160,1024] do
    let (.returned,d) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "return"
    unless d.ticks == 132 do failTest "ticks"
  for steps in [:132] do
    let (.abort .steps,_) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "budget"
  let some (_,early) := Detach.cut p f g 0 | failTest "early"
  if (Ending.release p f early).isSome then failTest "unserved connection"
  for n in [:4] do
    let (.running,d) := Raw.run Raw.machine p Ending.enough c (xs.take (163+n))
      | failTest "premature return"
    let site := [71,74,75,76][n]?.getD 0
    unless d.ticks == 128+n && place Raw.machine d.live.stack == site do failTest "drop order"
    if (Ending.release p f {u with ctrl := {d with ticks := d.ticks+1}}).isSome then
      failTest "changed cursor"
  IO.println "Echo finite return: 167 transitions, 132 ticks, counter then mutex, result 0."
  IO.println "Echo finite return checked 4 budgets and rejected 132 shortages, early poll and 4 edits."
  let some (p,f,s,_,_,g,a,v,q,last) := Park.Recheck.check bytes | failTest "repeated load"
  let some (c,pre) := recording p f s g 0 | failTest "early tape"
  let b := Park.Recheck.limit
  let some retry := follow p f b 6 (Park.resume p b a) | failTest "resumed path"
  let some compare := follow p f b 2 (Park.Recheck.loaded p v) | failTest "repeated comparison"
  let xs := pre ++ [{switches := true}] ++ retry ++ [({} : Raw.Advice)] ++ compare ++ Ending.ops
  unless pre.length == 164 && xs.length == 178 && last.ticks == 138 && Ending.returned p q do
    failTest "second length or result"
  for steps in [138,139,160,1024] do
    let (.returned,d) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "second return"
    unless d.ticks == 138 do failTest "second ticks"
  for steps in [:138] do
    let (.abort .steps,_) := Raw.run Raw.machine p ⟨steps,3⟩ c xs | failTest "second budget"
  for (n,site,tick) in [(164,72,128),(165,73,129),(171,68,131),(172,69,132),(174,71,134)] do
    let (_,d) := Raw.run Raw.machine p b c (xs.take n)
    unless d.ticks == tick && place Raw.machine d.live.stack == site do failTest "retry cursor"
  if (Park.Recheck.retry p f u).isSome then failTest "late result used as an early poll"
  if (Ending.releaseAt b p f a).isSome then failTest "release before second poll"
  IO.println "Echo replayed park and the second poll through return in 178 transitions, 138 ticks."
  IO.println "Echo retry checked 4 budgets, 138 shortages, 5 cursors and 2 wrong continuations."
  retire p f s u a v q
  IO.println "Echo ran both drops and returned zero in 4 poll orders with 3 wrapper assignments each."
  IO.println "Checked every intermediate registry, 4 live-worker refusals and 12 changed cleanup inputs."
  IO.println "Echo joined 12 wake schedules to the second load and return. All ended within 3 selections."
  IO.println "Rejected 30 early releases, 30 duplicate selections and 24 changed counter tables."
  IO.println "Echo joined 21 earlier schedules in at most 5 selections and rejected 90 early releases."
