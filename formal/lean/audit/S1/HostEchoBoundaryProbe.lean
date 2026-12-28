import HostEchoBoundary

open Makoto.S1 Raw Full Goal HostLive HostLive.StaticFlow
open HostReserve.VC.Package.Echo
set_option autoImplicit false
set_option maxRecDepth 8192

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

private def refused (p : Schema.Program) (i : Nat) (b : Budget) (fuel : Nat) : Option (Nat × Nat) :=
  match Calls.enter p i [] b fuel with
  | .rejected .limit site ticks => some (site,ticks)
  | _ => none

private def callback (p : Schema.Program) (r s x y : Int) : IO Unit := do
  let args := [EchoLock.stats r s,EchoLock.Record.word x,EchoLock.Record.word y]
  let request := HostReserve.VC.actual
    {Parent.root with fid := 13,args,fuel := 26,budget := ⟨26,2⟩} Parent.grant (Parent.inputsAt 1)
  let .success ok := HostReserve.enter p request | throw (IO.userError "callback did not return")
  let m := ok.memory.host
  require (m.calls.live.fid == 13 && m.calls.saved.isEmpty && m.world.history.isEmpty &&
    ok.value == Full.unit && m.calls.live.store.locals[0]? == some (EchoLock.Record.recValue r s x y))
    "lost mutation"
  for (steps,depth,fuel) in [(26,1,26),(0,2,26),(26,2,0)] do
    let short := {request with budget := ⟨steps,depth⟩,fuel}
    let .rejected .limit .. := HostReserve.enter p short | throw (IO.userError "short callback")

private def boundary (p : Schema.Program) : IO Unit := do
  let u : Int := 18446744073709551615
  for (r,s,x,y) in [(0,0,1,1),(7,2,3,9),(u,u,1,1),(u,1,2,3),(1,8,0,1),(9,1,0,u)] do
    callback p r s x y
  let main := HostReserve.VC.actual Parent.root Parent.grant (Parent.inputsAt (-2))
  let .success out := HostReserve.enter p main | throw (IO.userError "listen failure")
  require (out.state.ticks == 27 && out.value == Full.number 1 .U8) "listen failure return"
  let .rejected .invalid 12 29 := HostReserve.enter p Parent.request
    | throw (IO.userError "missing mutex refusal")
  let .rejected .limit .. := HostReserve.enter p {Parent.request with budget := ⟨2,3⟩}
    | throw (IO.userError "parent short steps")
  for i in [7,14] do
    let some f := p.fns[i]? | throw (IO.userError "worker")
    for j in [1,2] do
      let some l := f.locals[j]? | throw (IO.userError "shared parameter")
      let edit := {f with locals := f.locals.set j {l with ty := .Int .U64}}
      require (!(handles {p with fns := p.fns.set i edit} i)) "shared parameter edit"
  let some f := p.fns[13]? | throw (IO.userError "callback")
  let some g := p.fns[16]? | throw (IO.userError "updater")
  let some h := p.fns[24]? | throw (IO.userError "mutex")
  require (!(EchoReserve.Callback.check {p with fns := p.fns.set 13 {f with ensures := []}}))
    "erased callback contract"
  require (!(EchoReserve.Callback.check {p with fns := p.fns.set 16 {g with body := none}}))
    "absent updater"
  require (!(Parent.check {p with fns := p.fns.set 24 {h with intrinsic := some (.Sync .AtomicNew)}}))
    "wrong synchronization operation"
  let some first := Raw.beginAt machine p 13 | throw (IO.userError "callback entry")
  require (!LocalReplay.tree p ⟨26,2⟩ 25 first) "control tree misses longest branch"

def main (paths : List String) : IO Unit := do
  let [file] := paths | throw (IO.userError "expected echo/core.json")
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := HostReserve.VC.Package.Echo.inspect bs | throw (IO.userError "Echo release")
  require (EchoModel.decode (bs ++ [32])).isNone "noncanonical Core"
  require (slots == [5,8,9,6,11,12,17,19,20]) "slot identity"
  let some rows := EchoProgram.collect p | throw (IO.userError "function questions")
  let used := rows.filter fun r => slots.contains r.1
  require (used.length == 9 && (used.map Prod.snd).flatten.length == 145) "selected rows"
  let blocked := p.examples.filter fun e => (ExampleGoals.plan p e).isNone
  require (blocked.map (·.callee) == [15,15,16,16]) "scalar-only refusal"
  let some examples := p.examples.mapM (ExampleGoals.transcript p) | throw (IO.userError "examples")
  require (examples.flatten.length == 40 &&
    (examples.flatten.filter fun r => r.1 == .refinement).length == 6) "transcript"
  for (e,i) in p.examples.zipIdx do
    let changed := p.examples.set i {e with positive := !e.positive}
    require (!(EchoDeclarations.verify {p with examples := changed})) "example polarity"
  let some sender := p.fns[5]? | throw (IO.userError "sender")
  let some pre := sender.requires.head? | throw (IO.userError "clause")
  let extra := {pre with prop := {pre.prop with kind := .Call 0 []}}
  for i in [5,8,9,17] do
    let some f := p.fns[i]? | throw (IO.userError "body")
    let changed := {f with requires := extra :: f.requires}
    require (!(ready {p with fns := p.fns.set i changed})) "unsupported source contract"
  let masked := Subset.program p EchoSelection.slots.contains
  for i in [11,12,19] do
    for (steps,depth,fuel) in [(100,0,1000),(100,5,0),(0,5,1000),(100,1,1000)] do
      let budget : Budget := ⟨steps,depth⟩
      let before := refused masked i budget fuel
      require (before.isSome && before == refused p i budget fuel) s!"limit transfer at {i}"
  let covered := rows.filter fun row => ordinary.contains row.1
  require (covered.map Prod.fst == [5,6,8,9,11,12,13,15,16,17,18,19,20] &&
    (covered.map Prod.snd).flatten.length == 168 &&
    (rows.map Prod.snd).flatten.length == 189) "ordinary execution table"
  boundary p
  IO.println "Echo checked 13 of 16 bodies covering 168 of 189 goals, 40 example questions including 6 refinement duties."
  IO.println "Matched 12 resource refusals and rejected 14 polarity, 4 contract and 1 Core edits."
  IO.println "Verified 6 callbacks, 18 short runs and 8 controls. Parent refused MutexNew at site 12 tick 29."
