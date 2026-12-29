import HostMixedRefusedLaunch

/-! Compare a changed allocation oracle with the selected service
    on one installation. At or below the publication tick the outer
    driver delegates. Above that tick a differing answer exits. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}

namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}

section
variable {budget : Raw.Budget} {req : Request} {v last : Mutex.Start}

theorem skippedCall (made : make p b q = some req) (dep : b.depth = budget.depth) :
    Agree p budget o u q := by
  intro w wrap
  obtain ⟨_,_,call,_⟩ := (prepared made).source
  obtain ⟨_,_,_,_,again,_⟩ := (verified wrap).call
  have eq := (Clock.sameWrapper call.room again.room dep p w o).1
  rw [eq,notWrapped made] at wrap
  contradiction

theorem skippedNode (noneAt : current q = none) :
    Agree p budget o u q := by
  intro w wrap
  simp [wrapper,noneAt] at wrap

theorem covered (stable : machine p budget o m = m) (same : Agree p budget o u q) :
    (machine p budget u m).dispatch q = m.dispatch q := by
  rw [consistent same,stable]

theorem visible (wrap : wrapper p b v = some w) (dep : b.depth = budget.depth)
    (stable : machine p budget o m = m)
    (send : m.dispatch v = .next (Constructor.result p b v w o)) (u : Heap.Oracle) :
    (machine p budget u m).dispatch v =
      if budget.steps ≤ v.ctrl.ticks ∨ u v.data.next = o v.data.next
      then .next (Constructor.result p b v w o) else .next (flipped p b o v w) := by
  split
  · rename_i yes
    refine (covered stable ?_).trans send
    intro x seen
    obtain ⟨_,_,_,_,call,_⟩ := (verified seen).call
    exact yes.resolve_left (Nat.not_le_of_gt call.room)
  rename_i no
  have room : v.ctrl.ticks < budget.steps := Nat.lt_of_not_le (fun le => no (.inl le))
  have diff : u v.data.next ≠ o v.data.next := fun eq => no (.inr eq)
  obtain ⟨_,_,_,_,call,_⟩ := (verified wrap).call
  obtain ⟨same,reply⟩ := Clock.sameWrapper call.room room dep p w u
  rw [again (same.trans wrap),reply,flippedResult diff]

#print axioms skippedCall
#print axioms skippedNode
#print axioms covered
#print axioms visible
end

/-! Allow a replacement service to handle the ordinary accept
    and every later dispatch. Before tick 38 only the selected
    dispatch must agree. The replacement keeps its own arithmetic. -/

namespace Prefix
variable {minimum slice : Nat}
variable {kind : Tasks.Kind} {dest : Mutex.Start} {cell : Tasks.Cell Raw.Full.Value}
    {last : Mutex.Start} {req : Request} {budget : Raw.Budget}

def Below (reference candidate : Mutex.Machine) : Prop :=
  ∀ q, q.ctrl.ticks < 38 → candidate.dispatch q = reference.dispatch q

theorem Below.wrap (same : Below m d) (p : Schema.Program) (b : Raw.Budget) (u : Heap.Oracle) :
    Below (machine p b u m) (machine p b u d) := by
  intro q early
  simp only [machine,driver,Constructor.fallback,same q early]

theorem Below.triple (same : Below (machine p budget u m) d)
    (early : q.ctrl.ticks+2 < 38) (made : make p b q = some req)
    (wrap : wrapper p b (registered p b q req r.cells.next) = some w)
    (dep : b.depth = budget.depth) (stable : machine p budget o m = m)
    (create : m.dispatch q = .newCell req.cell (registered p b q req))
    (send : m.dispatch (registered p b q req r.cells.next) =
      .next (Constructor.result p b (registered p b q req r.cells.next) w o))
    (noneAt : current (Constructor.result p b (registered p b q req r.cells.next) w o) = none)
    (consume : m.dispatch (Constructor.result p b (registered p b q req r.cells.next) w o) =
      .next last)
    (denied : m.dispatch (flipped p b o (registered p b q req r.cells.next) w) =
      .ret (number 2 .U8)) (n : Nat) :
    advance d (n+3) r q =
      if budget.steps ≤ q.ctrl.ticks+1 ∨ u q.data.next = o q.data.next
      then advance d n (Clock.installed r req.cell last) last else .exit (number 2 .U8) := by
  let v := registered p b q req r.cells.next
  let z := Constructor.result p b v w o
  let y := flipped p b o v w
  obtain ⟨_,_,_,_,call,_⟩ := (verified wrap).call
  have issued : v.ctrl.ticks = q.ctrl.ticks+1 := issueAt made r.cells.next
  have published : z.ctrl.ticks = v.ctrl.ticks+1 := call.tick
  have blind : y.ctrl.ticks = z.ctrl.ticks := rfl
  have first : d.dispatch q = .newCell req.cell (registered p b q req) := by
    rw [same q (by omega)]
    exact (covered stable (skippedCall made dep)).trans create
  have second : d.dispatch v =
      if budget.steps ≤ q.ctrl.ticks+1 ∨ u q.data.next = o q.data.next then .next z else .next y := by
    rw [same v (by omega)]
    have h := visible wrap dep stable send u
    rw [issueAt made] at h
    exact h
  have yes : d.dispatch z = .next last := by
    rw [same z (by omega)]
    exact (covered stable (skippedNode noneAt)).trans consume
  have no : d.dispatch y = .ret (number 2 .U8) := by
    rw [same y (by omega)]
    exact (covered stable (skippedNode (q := y) noneAt)).trans denied
  have rewriteRows :
      (((Clock.installed r req.cell v).resume 1 10 z).resume 1 10 last) =
        Clock.installed r req.cell last := by
    simp only [Clock.installed,Tasks.Pool.resume,Tasks.Table.put,
      Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq]
    exact ⟨⟨trivial,by funext j; split <;> simp_all⟩,trivial⟩
  rw [advance,first]
  change advance d (n+2) (Clock.installed r req.cell v) v = _
  rw [advance,second]
  by_cases bit : budget.steps ≤ q.ctrl.ticks+1 ∨ u q.data.next = o q.data.next
  · rw [if_pos bit,if_pos bit]
    change advance d (n+1) ((Clock.installed r req.cell v).resume 1 10 z) z = _
    rw [advance,yes]
    change advance d n (((Clock.installed r req.cell v).resume 1 10 z).resume 1 10 last) last = _
    rw [rewriteRows]
  rw [if_neg bit,if_neg bit]
  change advance d (n+1) ((Clock.installed r req.cell v).resume 1 10 y) y = _
  rw [advance,no]

theorem Below.compared (same : Below (Clock.renew p a minimum slice worker) d)
    (ok : Clock.install p (recap a 38) q r.cells.next kind = some (cell,dest))
    (stage : Staged q kind) (room : 38 ≤ minimum) (early : q.ctrl.ticks + 5 ≤ 38)
    (pos : 0 < slice) (u : Heap.Oracle) (i n : Nat) :
    let run := machine p (recap a i).budget u d
    advance run (n+3) r q =
      if i ≤ q.ctrl.ticks+1 ∨ u q.data.next = a.oracle q.data.next then
        advance run n (Clock.installed r cell dest) dest else .exit (number 2 .U8) := by
  obtain ⟨req,w,made,wrap,rfl,create,send,noneAt,consume,answer⟩ :=
    served (r := r) (a := a) ok stage room (Nat.le_trans early room) slice worker
  exact Below.triple (q := q) (r := r) (same.wrap p (recap a i).budget u) (by omega)
    made wrap rfl (Clock.activeEntry pos i minimum p a worker) create send noneAt consume answer n

#print axioms Below.wrap
#print axioms Below.triple
#print axioms Below.compared
end Prefix

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
