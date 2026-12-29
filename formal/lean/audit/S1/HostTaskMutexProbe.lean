import HostTaskMutexEcho
import HostTaskMutexRun

/-! Read the two counters from each captured job and compare every
    live prefix with an independently calculated saturating update.
    Include early join, wrong cell, dropped owner and fault controls. -/
open Makoto.S1 HostReserve.VC.Scheduled HostReserve.VC.Scheduled.Mutex
open EchoLock (Request V)
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Makoto.S1.HostReserve.VC.Scheduled.Mutex.Echo

def read (p : Schema.Program) (stmt : Schema.Stmt) :
    List EchoLock.Frame → Option (List Request)
  | [] => some []
  | u::frames => do
    let q ← EchoLock.capture p stmt u
    guard (q.id = 1)
    let later ← read p stmt frames
    return q::later

theorem captured {p : Schema.Program} {stmt : Schema.Stmt} {frames : List EchoLock.Frame}
    {qs : List Request} (ok : read p stmt frames = some qs) : captures p stmt qs := by
  induction frames generalizing qs with
  | nil =>
    change some [] = some qs at ok
    cases ok
    simp [captures]
  | cons u tail ih =>
    change (do
      let q ← EchoLock.capture p stmt u
      guard (q.id = 1)
      let later ← read p stmt tail
      return q::later) = some qs at ok
    cases hit : EchoLock.capture p stmt u with
    | none => simp [hit] at ok
    | some q =>
      by_cases right : q.id = 1
      · cases rest : read p stmt tail with
        | none => simp [hit,guard,rest] at ok
        | some jobs =>
          simp [hit,guard,right,rest] at ok
          subst qs
          intro x mem
          rcases List.mem_cons.mp mem with first|later
          · exact first.symm ▸ ⟨right,u,hit⟩
          · exact ih rest x later
      · simp [hit,guard,right] at ok
        contradiction

end Makoto.S1.HostReserve.VC.Scheduled.Mutex.Echo

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []
private def budget : Raw.Budget := ⟨26,2⟩
private def root : Mutex.State V obs := Tasks.initial 0 (.task .start)
private def limit : Int := 18446744073709551615

private def caller (x y : Int) (id : Nat := 1) : EchoLock.Frame :=
  let slots := ((List.replicate 38 Raw.Full.empty).set 16
    (Raw.Full.number x .U64)).set 17 (Raw.Full.number y .U64)
  ⟨⟨slots,[],[]⟩,fun j => if j = 1 then some id else none⟩

private def decision (id : Nat) (spawn : Bool := true) : Decision :=
  ⟨id,spawn,fun n => n % 2 == 1⟩

private def xrefs := [7,9,7]
private def yrefs := [11,9,9]

private def refs (r : Mutex.Pool V obs) : Bool :=
  let v := Owners.lift (Mutex.view (A := V) xrefs yrefs obs)
  let one := v.ids (r.tasks.read 1)
  let two := v.ids (r.tasks.read 2)
  let split := (r.tasks.read 2).isSome
  one == (if split then xrefs else xrefs ++ yrefs) && two == (if split then yrefs else []) &&
    [7,9,11,13].all (fun i => v.count r.tasks i == (xrefs ++ yrefs).count i)

private def prefixCheck (p : Schema.Program) (left right : List Request) (r s : Int)
    (spawn : Bool) (steps : List Nat) : IO Nat := do
  let old := EchoLock.stats r s
  let run := tick p old (left.map (Echo.record p budget 26)) (right.map (Echo.record p budget 26))
    (obs := obs)
  let .running initial := root | failCase "no initial pool"
  let some (.running allocated) := run initial (decision 1) | failCase "no mutex"
  let some (.running forked) := run allocated (decision 1 spawn) | failCase "spawn blocked"
  unless refs initial && refs allocated && refs forked do failCase "ownership split failed"
  let mut a := r
  let mut z := s
  let mut pool := forked
  let mut l : List (Int × Int) := [(0,3),(1,10)]
  let mut w : List (Int × Int) := [(5,0),(2,0)]
  for id in steps do
    let (x,y)::more := (if id = 1 then l else w) | failCase "bad order"
    if id = 1 then l := more else w := more
    a := min limit (a+x)
    z := min a (min limit (z+y))
    let some (.running changed) := run pool (decision id) | failCase "callback failed"
    let some ⟨.mutex,2,.value after⟩ := changed.cells.read 1 | failCase "lost mutex"
    unless refs changed && EchoLock.statsValue after && decide (after = EchoLock.stats a z) do
      failCase "counter update changed"
    pool := changed
  if spawn then
    let some (.running done) := run pool (decision 2) | failCase "worker completion failed"
    let some (.running joined) := run done (decision 1) | failCase "join failed"
    unless refs done && refs joined && (joined.tasks.read 2).isNone do failCase "join lost references"
    pool := joined
  let some (.exit .completed) := run pool (decision 1) | failCase "parent failed"
  let ds := [decision 1,decision 1 spawn] ++ steps.map (fun i => decision i) ++
    (if spawn then [decision 2,decision 1] else []) ++ [decision 1]
  let some (.exit .completed) := execute p old (left.map (Echo.record p budget 26))
    (right.map (Echo.record p budget 26)) root ds | failCase "schedule rejected"
  unless ds.length == (if spawn then left.length + right.length + 5 else left.length + 3) do
    failCase "wrong bound"
  return ds.length

private def controls (p : Schema.Program) (stmt : Schema.Stmt) (q : Request) : IO Nat := do
  let old := EchoLock.stats 0 0
  let p1 := decision 1
  let w1 := decision 2
  let a := [Echo.record p budget 26 q]
  let run := tick p old a a (obs := obs)
  let some (.running both) := execute p old a a root [p1,p1] | failCase "expected two tasks"
  let some (.running wait) := run both p1 | failCase "expected waiting join"
  let noCell := both.replaceCell 1 none
  let invalid := both.replaceCell 1 (some ⟨.atomic,2,.value old⟩)
  let wrong := both.replaceCell 1 (some ⟨.mutex,1,.value old⟩)
  let lost := {both with tasks := both.tasks.put 2 none}
  let fault (b : Raw.Budget) (n : Nat) : Bool :=
    match execute p old [Echo.record p b n q] [] root [p1,p1,p1] with
    | some (.fault .invalid) => true
    | _ => false
  let bad := [(run wait p1).isNone,(run noCell p1).isNone,(run invalid w1).isNone,
    (run wrong p1).isNone,!refs lost,(run lost w1).isNone,
    (Echo.read p stmt [caller 0 1 2]).isNone,(Echo.read p stmt [caller (-1) 0]).isNone,
    (Echo.read p {stmt with site := 46} [caller 0 0]).isNone,
    fault ⟨26,1⟩ 26,fault ⟨1,2⟩ 26,fault budget 0]
  unless bad.all id do failCase "bad control admitted"
  return bad.length

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoLock.Record.verifyLock bs do failCase "unverified Echo lock"
  let some p := EchoLock.decode bs | failCase "bad Core"
  let some (stmt,_) := EchoLock.locate p | failCase "missing lock"
  let some left := Echo.read p stmt [caller 0 3,caller 1 10] | failCase "missing parent capture"
  let some right := Echo.read p stmt [caller 5 0,caller 2 0] | failCase "missing worker capture"
  let orders := [[1,1,2,2],[1,2,1,2],[1,2,2,1],[2,1,1,2],[2,1,2,1],[2,2,1,1]]
  let mut pools := 0
  let mut runs := 0
  for (r,s) in [(0,0),(1,0),(8,2),(limit-1,limit-2),(limit,limit)] do
    for order in orders do
      pools := pools + (← prefixCheck p left right r s true order)
      runs := runs + 1
    pools := pools + (← prefixCheck p left right r s false [1,1])
    runs := runs + 1
  let some q := left.head? | failCase "empty requests"
  let total ← controls p stmt q
  IO.println s!"echo: {runs} schedules, {pools} live pools, {total} controls"
