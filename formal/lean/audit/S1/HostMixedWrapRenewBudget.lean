import HostMixedCounterRenewReady

/-! When only the first constructor is funded, both publications
    use the service oracle. This reference request is used solely to
    describe the states. The caller still supplies the actual machine,
    tape, allocation cursor, stock, initial frame and scheduling duties. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

def reference (req service : HostBox.Request emptyObs) (n : Nat) :=
  {req with
    budget := {req.budget with steps := n+7}
    oracle := fun i =>
      if i = req.next ∨ i = req.next+1 then service.oracle i else req.oracle i}

theorem clock (req service : HostBox.Request emptyObs) (n : Nat) :
    n+2+3+1 < (reference req service n).budget.steps := Nat.lt_succ_self _

theorem bits (req service : HostBox.Request emptyObs) (n : Nat) :
    let z := reference req service n
    z.oracle z.next = service.oracle req.next ∧
      z.oracle (z.next+1) = service.oracle (req.next+1) := by simp [reference]

theorem context (h : Context p req r x q addr cap)
    (service : HostBox.Request emptyObs) (n : Nat) :
    Context p (reference req service n) r x q addr cap := by
  have run := h.first
  exact ⟨h.toShape,⟨run.shape,run.parent,run.child,run.depth,run.deep,run.run,run.word⟩,
    h.second,h.frame⟩

theorem funded (mk : make p req.budget (node req r x q addr y) = some j)
    (time : (position r x q y).ticks < req.budget.steps) (service : HostBox.Request emptyObs) :
    let z := reference req service (position r x q y).ticks
    let a := node z r x q addr y
    make p z.budget a = some j ∧
      registered p z.budget a j 1 = registered p req.budget a j 1 := by
  intro z a
  have paid : a.ctrl.ticks < z.budget.steps := by
    have large := clock req service (position r x q y).ticks
    change (position r x q y).ticks < (reference req service (position r x q y).ticks).budget.steps
    omega
  obtain ⟨made,same⟩ := Clock.sameMake (q := a) (b := req.budget) time paid rfl p j 1
  exact ⟨made.trans mk,same⟩

theorem slot (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    j.atSite = Decision.instruction ∧ j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ := by
  obtain ⟨_,seen,which,cell⟩ := Decision.made h (shape h (sites h ok).1).1 filled time
  cases Option.some.inj (seen.symm.trans mk)
  exact ⟨which,cell⟩

#print axioms clock
#print axioms bits
#print axioms context
#print axioms funded
#print axioms slot
end Reader.Limit.Decision.FirstWrap.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
