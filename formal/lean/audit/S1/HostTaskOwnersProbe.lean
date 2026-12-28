import HostTaskOwnersPair

/-! At every live pool, account for a list with repeated references.
    Exercise limits, host replies, independent allocation grants, both
    fork answers and worker-first or parent-first scheduling. -/
open Makoto.S1 Raw.Full HostLive HostReserve.VC.Scheduled HostReserve.VC.Scheduled.Pair
set_option autoImplicit false

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def obs : HostBox.Obs := fun _ _ => []
private def respond (v : Fin 256) (a : HostLive.Site) :
    {r : Host.Reply // Host.Admitted obs a.call a.initial r} :=
  if h : a.call.op = .random ∧ a.call.n = 1 ∧ a.initial.buf.length = 1 then
    ⟨⟨0,[v]⟩,by
      simp [Host.Admitted,Host.rangeOK,Host.bounds,h.1,h.2.1,h.2.2,Host.shape,Host.endpoints,
        Host.success,Host.Inside,Host.deterministic]
      decide⟩
  else Host.fallback obs a.call a.initial

private def job (x : Int) (base n : Nat) : HostReserve.VC.Input :=
  ⟨5,[number x .I64],⟨4,1⟩,n,base,Effects.World.finite [],Calls.noInput⟩

private def limits (fuel next : Nat) : Gate.Limits :=
  ⟨⟨160,3⟩,fuel,next,Effects.World.finite [],Calls.noInput⟩

private def left := [7,9,7]
private def right := [11,9,9]
private def ownerView := HostReserve.VC.Scheduled.Owners.lift (Pair.Owners.view left right obs)

private def slots (r : Pool obs) (i : Nat) := ownerView.ids (r.tasks.read i)

private def counts (r : Pool obs) : Bool :=
  [7,9,11,13].all fun j => ownerView.count r.tasks j == (left ++ right).count j

theorem Makoto.S1.HostReserve.VC.Scheduled.Pair.Owners.countsOfAligned
    {r : Pool obs} {s : SharedHeap.State} (aligned : SharedHeap.Schedule.Aligned ownerView s r.tasks)
    (same : s.refs.Perm (left ++ right)) : counts r = true := by
  apply List.all_eq_true.mpr
  intro j _
  exact beq_iff_eq.mpr ((aligned.count j).symm.trans (same.count_eq j))

private def inspect (r : Pool obs) (spawn : Bool) : IO Unit := do
  let refs := left ++ right
  unless (slots r 1 ++ slots r 2) == refs do failCase "lost or duplicated references"
  unless counts r do failCase "wrong reference count"
  if (r.tasks.read 2).isSome then
    unless spawn && slots r 1 == left && slots r 2 == right do failCase "wrong partition"
  else
    unless slots r 1 == refs do failCase "bad refusal or join"

private def trial (p : Schema.Program) (a b : HostReserve.VC.Input)
    (spawn workerFirst l r : Bool) : IO Nat := do
  let parent : Decision obs := ⟨1,spawn,.offer l (respond 19)⟩
  let child : Decision obs := ⟨2,true,.offer r (respond 237)⟩
  let x := List.replicate 100 parent
  let y := List.replicate 100 child
  let mut pool : Pool obs := SharedHeap.Schedule.startPool 0 (.task .fork)
  inspect pool spawn
  let mut moves := 0
  let mut ready := false
  let mut blocked := false
  let mut joined := false
  for d in parent :: (if workerFirst then y ++ x else x ++ y ++ x) do
    let some out := tick p a b pool d | do
      if d.id == 1 then blocked := true
      continue
    moves := moves+1
    match out with
    | .fault _ => failCase "task fault"
    | .exit (.done _ other) =>
      unless spawn == other.isSome && spawn == joined && spawn == ready &&
          (spawn && !workerFirst) == blocked && moves ≤ ceiling a b do failCase "incomplete run"
      return moves
    | .exit _ => failCase "malformed return"
    | .running next =>
      inspect next spawn
      if let some (.done 1 _) := next.tasks.read 2 then ready := true
      if (pool.tasks.read 2).isSome && (next.tasks.read 2).isNone then
        joined := true
        if (tick p a b next child).isSome then failCase "worker after join"
      pool := next
  failCase "missing result"

private def controls (p : Schema.Program) : IO Unit := do
  let parent : Decision obs := ⟨1,true,.offer true (respond 19)⟩
  let child : Decision obs := ⟨2,true,.offer false (respond 237)⟩
  let a := job (-41) 7 4
  let b := job 902 17 4
  let entry : Pool obs := SharedHeap.Schedule.startPool 0 (.task .fork)
  let some (.running forked) := tick p a b entry parent | failCase "fork refused"
  unless counts forked do failCase "missing fork references"
  if counts (forked.resume 1 0 (.task (.parent none))) then failCase "parent kept both lists"
  if counts {forked with tasks := forked.tasks.put 2 none} then failCase "lost child references"
  let .running waiting := run p a b (List.replicate 20 parent) (.running forked) |
    failCase "did not wait"
  if (tick p a b waiting parent).isSome then failCase "early join"
  let .running done := run p a b (List.replicate 20 child) (.running waiting) |
    failCase "worker did not return"
  if counts {done with tasks := done.tasks.put 2 none} then failCase "lost result references"
  if (fire done parent 0 (.join 2 0 fun _ => .task .bad)).isSome then failCase "wrong join tag"
  let some (.running joined) := tick p a b done parent | failCase "no join"
  if counts {joined with tasks := joined.tasks.put 2 (done.tasks.read 2)} then
    failCase "duplicated result references"
  if (fire joined parent 0 (.join 2 1 fun _ => .task .bad)).isSome then failCase "double join"

def main (paths : List String) : IO Unit := do
  let [box,gate] := paths | failCase "expected post and Gate Core"
  let some p := HostReserve.StaticBox.Keep.verify (← IO.FS.readBinFile box).data.toList |
    failCase "bad box program"
  let bs := (← IO.FS.readBinFile gate).data.toList
  unless GateRaw.Bundle.Depth.verify bs do failCase "bad Gate program"
  let some g := GateRaw.Release.decode bs | failCase "Gate decode"
  controls p
  let mut states := 0
  let mut paths := 0
  for spawn in [true,false] do
    for workerFirst in [true,false] do
      for l in [true,false] do
        for r in [true,false] do
          for (n,m) in [(4,4),(3,4),(4,3),(0,0)] do
            states := states + (← trial p (job (-41) 7 n) (job 902 17 m) spawn workerFirst l r)
            paths := paths+1
      for n in [0,1,220] do
        states := states + (← trial g (Gate.job (limits n 10) 6) (Gate.job (limits n 20) 5)
          spawn workerFirst false false)
        paths := paths+1
  IO.println s!"Scheduled references, {paths} runs, {states} live pools, 6 references, 3 distinct, 7 controls"
