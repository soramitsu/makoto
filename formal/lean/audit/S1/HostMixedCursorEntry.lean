import HostMixedCursorScan

/-! Rebase before the first step, with no successful-listener
    assumption. Relate the two actual decoded entries before using
    their scheduler obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)

theorem enterAt (p : Schema.Program) (a : HostBox.Request obs) :
    Dispatch.start p a = raised a.next (Dispatch.start p (origin a)) := by
  unfold Dispatch.start
  simp only [origin]
  split
  · rfl
  split
  · split
    · rename_i t _
      exact evaluation a.next p _ a.budget a.oracle _ _
        (HostBox.start (origin a) _ t)
    rfl
  rfl

theorem readAt (bs : List UInt8) (a : HostBox.Request obs) :
    Dispatch.read bs a = raised a.next (Dispatch.read bs (origin a)) := by
  unfold Dispatch.read
  cases EchoLock.decode bs with
  | none => rfl
  | some prog => exact enterAt prog a

theorem sameInitial {a : HostBox.Request emptyObs} {r t : Clock.Setup}
    (ready : Clock.Ready bs p a r) (normal : Clock.Ready bs p (origin a) t) :
    drop a.next r.initial = t.initial := by
  have eq := enterAt p (recap a 38)
  rw [ready.start] at eq
  change Dispatch.Result.handoff r.initial =
    raised a.next (Dispatch.start p (recap (origin a) 38)) at eq
  rw [normal.start] at eq
  have same : r.initial = add a.next t.initial := Dispatch.Result.handoff.inj eq
  rw [same,lower]

theorem aligned [Meaning] {a : HostBox.Request emptyObs} {r t : Clock.Setup}
    (ready : Clock.Ready bs p a r) (normal : Clock.Ready bs p (origin a) t)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (m : Mutex.Machine) :
    Coverage.Result p (recap a n) f (shift a.next m) true (Dispatch.read bs (recap a n)) ↔
      Coverage.Result p (recap (origin a) n) f m true (Dispatch.read bs (recap (origin a) n)) :=
  matched ready normal (sameInitial ready normal) slot out m


#print axioms enterAt
#print axioms readAt
#print axioms sameInitial
#print axioms aligned
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
