import HostFuelWindows

/-! Use the paired Windows reader at the actual package entry. Compute
    every selector from the active task, the answer and the spawn result.
    Replay exactly two choices for each supported tick, leaving a refused
    operation or deadlock outside the final live task projection. -/
open Makoto.S1 HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint.Passage.Frontier.ListenerSteps
open Coverage.Transcript.ServiceRows
open Cooperative Cooperative.Network Registry.Simulation
open Tasks.Selection.Terminal (play)
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def receipt (receipts name : String) : IO (List UInt8 × List (List UInt8)) := do
  let dir := System.FilePath.mk receipts / name
  let file := (← IO.FS.readBinFile (dir / "ofuda")).data.toList
  let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
  let files ← (List.range count).mapM fun i => do
    return (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList
  return (file,files)

private def codes : Codes Nat := ⟨0,1,2⟩

private def answerAt (i mode turn : Nat) : Network.Answer Nat :=
  let test := mode == 1 || (mode == 2 && turn % 3 == 1)
  let arg := if mode == 3 then never else if i == 1 then 2 else 1
  ⟨{condition := test,failed := mode == 4},mode != 0,arg,i,0,Nat.add⟩

private def blocked : Network.Terminal Nat → Bool
  | .invalid | .deadlock => true
  | _ => false

private def status : Network.Terminal Nat → Nat × Nat × Option Raw.Trap
  | .live => (0,0,none)
  | .returned v => (1,v,none)
  | .fault e => (2,0,some e)
  | .invalid => (3,0,none)
  | .deadlock => (4,0,none)

private def summary (s : Network.Pool Nat) :=
  (status s.stop,s.current.id,s.spent,s.seed,s.next,s.locks,s.now,s.log.length)

private abbrev Choice := Tasks.Selection.Terminal.Decision (Response Nat) Raw.Trap

private def exercise {C : Type} (cur : Raw.Cursor C) (p : Schema.Program) (fid : Nat)
    (seed : Seed) (mode : Nat) (b : Raw.Budget) : IO (Nat × Nat × Nat × Nat × Option Raw.Trap) := do
  let some firstConfig := Raw.beginAt cur p fid | fail "entry"
  let m : Model C Nat := model cur p b
  let base := Tasks.initial 0 (⟨firstConfig,none⟩ : Job C Nat) (V := Response Nat) (F := Raw.Trap)
  let start : Network.System C Nat := Network.initial cur p fid seed
  let bound := 8*b.steps + 3
  let mut x := start
  let mut answers := []
  let mut reversed : List Choice := []
  for k in [:bound] do
    let s := x.pool
    unless s.spent ≤ b.steps && k ≤ 8*s.spent + 2 do fail "live prefix"
    let i := s.current.id
    let some q := x.stack i | fail "absent task"
    let a := answerAt i mode k
    let e := Registry.Simulation.event cur p b s a q
    let op := command cur p q
    let invalid := Registry.LockStack.reject {s with spent := e.state.ticks} a.arg op e.status e.mark
    let next := Network.tick cur p b codes x a
    unless invalid == ((status next.pool.stop).1 == 3) do fail "reject detector"
    if !blocked next.pool.stop then
      let ask : Choice := (i,.normal {answer := some (.inl (request s a))})
      let act : Choice := (i,.normal {grant := next.pool.next != s.next})
      reversed := act :: ask :: reversed
    answers := a :: answers
    x := next
    if (status x.pool.stop).1 != 0 then break
  let stopped := x.pool.stop
  let ds := reversed.reverse
  let expected := if blocked stopped then answers.length-1 else answers.length
  unless ds.length == 2*expected && ds.length ≤ 2*bound do fail "selector length"
  if (play m base [(1,.normal {})]).isSome then fail "accepted missing signal"
  let some result := play m base ds | fail "selector replay"
  match stopped,result with
  | .returned v,.exit (.inr w) => unless v == w do fail "return value"
  | .fault u,.fault v => unless u == v do fail "Core fault"
  | .deadlock,.running _ | .invalid,.running _ => pure ()
  | _,_ => fail "unexpected terminal or selector"
  let suffix := List.replicate (bound - answers.length) (answerAt 99 4 0)
  let full := answers.reverse ++ suffix
  let atBound := Network.run cur p b codes start full
  let later := Network.run cur p b codes atBound [answerAt 2 1 0,answerAt 1 2 1]
  unless full.length == bound && summary atBound.pool == summary x.pool &&
      summary later.pool == summary x.pool do fail "revived terminal"
  return (answers.length,ds.length,status stopped)

private def check (coreRoot x64Root armRoot name : String) : IO Unit := do
  let bs := (← IO.FS.readBinFile (System.FilePath.mk coreRoot / (name ++ ".json"))).data.toList
  let (xf,xs) ← receipt x64Root name
  let (yf,ys) ← receipt armRoot name
  let some (p,t,_,x,y,fid) := Balance.WindowsPair.scheduled bs xf xs yf ys 2 108 19 64 | fail name
  let total := (Discharged.published t).length
  unless p.entry == some fid && p.package == name && x.package == name && y.package == name &&
      total == xs.length && total == ys.length do fail "paired inventory"
  let mut runs := 0
  let mut moves := 0
  let mut terminals := [0,0,0,0,0]
  for steps in [0,1,7,32,64] do
    for mode in [:5] do
      for k in [0,17] do
        let seed := BitVec.ofNat 64 k
        let a ← exercise Raw.source p fid seed mode ⟨steps,8⟩
        let b ← exercise Raw.machine p fid seed mode ⟨steps,8⟩
        unless a == b do fail "cursor disagreement"
        let kind := a.2.2.1
        terminals := terminals.set kind ((terminals[kind]?.getD 0)+2)
        runs := runs + 2
        moves := moves + 2*a.2.1
  let [0,exits,faults,invalid,dead] := terminals | fail "unfinished"
  IO.println s!"{name} checked {total} pairs, {runs} stops and {moves} selectors. Returns {exits}, faults {faults}, invalid {invalid}, deadlocks {dead}."
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let coreRoot::x64Root::armRoot::packages := args | fail "inputs x64 arm [packages]"
  for name in (if packages.isEmpty then ["echo"] else packages) do
    unless ["echo","gate","codec","divrem","fill","ledger","mask","octet","pair","search",
      "transfer","workspace","crypto","files","tls"].contains name do fail "unknown package"
    check coreRoot x64Root armRoot name
