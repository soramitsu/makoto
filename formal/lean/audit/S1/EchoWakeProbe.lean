import EchoWakeExit

open Makoto.S1 Schema Raw.Full Tasks EchoCounter EchoWake
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def codes : Cooperative.Codes V := ⟨number 0 .I64,number (-1) .I64,number 1 .I64⟩

private def offered (d : Context) (s : Scene) : IO (Bool × List Scene) := do
  let u := s.pool
  let some ⟨.atomic,2,.node (.number x .U64) []⟩ := u.cells.read 3 | failCase "counter"
  let mut next : List Scene := []
  let mut stop := false
  match s.stage with
  | .load b => next := [⟨loaded d u x,.test (EchoCounter.word x) b⟩]
  | .test v b =>
    let z := decideAt d.entry d.limit v b
    next := [⟨parent d u z,z⟩]
  | .park b =>
    let (m,result) := Cooperative.park codes 128 Cooperative.never (statusOf codes s.stage)
    if b then
      unless result == some codes.ok && !m.permit do failCase "missed permit"
      next := [⟨parent d u (.load false),.load false⟩]
    else
      unless result.isNone && m.wait == .park none do failCase "did not block"
      next := [⟨u,.waiting⟩]
  | .waiting => pure ()
  | .woken b =>
    let t := Cooperative.resume (fun _ v => v) ⟨statusOf codes s.stage,unit⟩
    unless t.status.permit == b && t.status.wake.isNone && t.continuation == codes.ok do
      failCase "delivery"
    next := [⟨parent d u (.load b),.load b⟩]
  | .stop _ =>
    unless x == (d.limit : Int) do failCase "wrong count"
    stop := true
  for i in [2:u.tasks.next] do
    match u.tasks.read i with
    | some (.live t .serve) =>
      if stop then failCase "unserved connection"
      next := ⟨served d u i t x,s.stage⟩ :: next
    | some (.live t .notify) =>
      let m := Cooperative.unpark codes (statusOf codes s.stage)
      let expected := statusOf codes (post s.stage)
      unless m.wait == expected.wait && m.permit == expected.permit && m.wake == expected.wake do
        failCase "signal"
      next := ⟨u.resume i t .done,post s.stage⟩ :: next
    | some (.live t .done) => next := ⟨retire u i t,s.stage⟩ :: next
    | some (.done _ _) => pure ()
    | _ => failCase "unrecognized worker"
  if !stop && next.isEmpty then failCase "deadlock"
  return (stop,next)

structure Report where
  paths : Nat := 0
  longest : Nat := 0
  blocks : Nat := 0
  wakes : Nat := 0

private def walk (d : Context) (s : Scene) : Nat → IO Report
  | 0 => failCase "budget"
  | fuel+1 => do
    let (stop,next) ← offered d s
    let waiting := match s.stage with | .waiting => 1 | _ => 0
    let waking := match s.stage with | .woken _ => 1 | _ => 0
    let mut r : Report := {paths := if stop then 1 else 0,longest := 1,blocks := waiting,wakes := waking}
    for t in next do
      unless budget t < budget s do failCase "non-decreasing cost"
      let child ← walk d t fuel
      r := ⟨r.paths + child.paths,max r.longest (child.longest+1),r.blocks+child.blocks,r.wakes+child.wakes⟩
    return r

private def run (g : Func) : IO Unit := do
  let d : Context := ⟨g,2,3,2,10⟩
  let mut paths := 0
  let mut longest := 0
  let mut blocks := 0
  let mut wakes := 0
  for workers in [0:3] do
    let mut pool := (beginPool 3 2).resume 1 10 (.poll 2)
    for _ in [0:workers] do
      pool := {pool with tasks := pool.tasks.push (.live 14 .serve)}
    pool := pool.replaceCell 3 (some ⟨.atomic,2,EchoCounter.word ((2-workers : Nat) : Int)⟩)
    for credit in [false,true] do
      let s : Scene := ⟨pool,.load credit⟩
      let r ← walk d s (budget s + 1)
      unless r.paths > 0 && r.longest ≤ budget s + 1 do failCase "exit"
      paths := paths+r.paths
      longest := max longest r.longest
      blocks := blocks+r.blocks
      wakes := wakes+r.wakes
  IO.println s!"6 starting pools, {paths} schedules, at most {longest} steps"
  IO.println s!"{blocks} blocked prefixes, {wakes} awakened prefixes"

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | failCase "Core bytes"
  let some g := p.fns[10]? | failCase "entry"
  unless review bs && !review (bs ++ [0]) do failCase "projection"
  run g
