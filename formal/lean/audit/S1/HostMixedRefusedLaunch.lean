import HostMixedRefusedServed

/-! All three service dispatches leave no entry deadline test. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3600000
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
variable {kind : Tasks.Kind} {req : Request} {id : Nat}
    {dest : Mutex.Start} {minimum slice : Nat} {c : Tasks.Cell Raw.Full.Value}

theorem unrestrictedTriple (ok : Clock.install p (recap a 38) q r.cells.next kind =
      some (c,dest)) (stage : Staged q kind) (room : 38 ≤ minimum)
    (early : q.ctrl.ticks + 5 ≤ minimum) (n slice : Nat) (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    threshold p a.budget.depth a.oracle m (n+3) r q =
      threshold p a.budget.depth a.oracle m n (Clock.installed r c dest) dest := by
  obtain ⟨req,w,made,wrap,rfl,create,deliver,noneAt,consume,answer⟩ :=
    served (r := r) (a := a) ok stage room early slice worker
  let m := Clock.renew p a minimum slice worker
  let b := (recap a 38).budget
  let v := registered p b q req r.cells.next
  let z := Constructor.result p b v w a.oracle
  have done : bound p b.depth a.oracle m v = none := completeAt wrap noneAt answer
  have rewriteRows :
      (((Clock.installed r req.cell v).resume 1 10 z).resume 1 10 dest) =
        Clock.installed r req.cell dest := by
    simp only [Clock.installed,Tasks.Pool.resume,Tasks.Table.put,
      Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq]
    exact ⟨⟨trivial,by funext j; split <;> simp_all⟩,trivial⟩
  change threshold p b.depth a.oracle m (n+3) r q = _
  rw [threshold,created made,create]
  change threshold p b.depth a.oracle m (n+2) (Clock.installed r req.cell v) v = _
  rw [threshold,done,deliver]
  change threshold p b.depth a.oracle m (n+1) ((Clock.installed r req.cell v).resume 1 10 z) z = _
  rw [threshold,unasked noneAt,consume]
  change threshold p b.depth a.oracle m n
    (((Clock.installed r req.cell v).resume 1 10 z).resume 1 10 dest) dest = _
  rw [rewriteRows]
  rfl

#print axioms unrestrictedTriple
end

/-! Every successful setup passes the alternative tests at all
    entry deadlines. The seventh dispatch is never an allocation.
    When its service can reach tick 57, every deadline therefore
    selects the same launched pool. -/

section
variable {minimum slice : Nat}

theorem unrestricted (h : Clock.Ready bs p a s) (room : 38 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    threshold p a.budget.depth a.oracle m 7 (Clock.pool s.initial) s.initial = none := by
  let m := Clock.renew p a minimum slice worker
  let t := Clock.installed (Clock.pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle
  have one := unrestrictedTriple (r := Clock.pool s.initial) (a := a) (kind := .mutex)
    h.first (firstStage h) room (by rw [h.ticks.1];omega) 4 slice worker
  have two := unrestrictedTriple (r := t) (a := a) (kind := .atomic)
    h.second (secondStage h) room (by rw [h.ticks.2.1];omega) 1 slice worker
  have last : threshold p a.budget.depth a.oracle m 1 s.table s.parent = none := by
    rw [threshold,unasked h.clear.1]
    cases m.dispatch s.parent <;> rfl
  exact one.trans (two.trans last)

theorem allDeadlines (h : Clock.Ready bs p a s) (room : 38 ≤ minimum)
    (pos : 0 < slice) (worker : Raw.Budget) (i : Nat) :
    let m := Clock.renew p a minimum slice worker
    scan p (recap a i).budget a.oracle m 7 (Clock.pool s.initial) s.initial = true := by
  have eq := clock pos 7 i minimum p a worker (Clock.pool s.initial) s.initial
  dsimp only at eq ⊢
  rw [eq,unrestricted h room]
  rfl

theorem launched (h : Clock.Ready bs p a s) (room : 57 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) (i : Nat) :
    let m := Clock.renew p a minimum slice worker
    Window p a m s.initial 7 i ↔
      From p (recap a i).budget a.oracle m s.initial 7 (.running (Guard.launch s)) := by
  unfold Window
  dsimp only
  rw [unrestricted h (minimum := minimum) (by omega), (analyzed h room slice worker).1]
  exact Iff.rfl

#print axioms unrestricted
#print axioms allDeadlines
#print axioms launched
end

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
