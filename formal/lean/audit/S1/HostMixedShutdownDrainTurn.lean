import HostMixedShutdownDrainSleep

/-! Every listener turn lowers the phase and notification balance.
    Other turns leave the same listener in place. A notification is
    always charged to its issuing worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Drain
open Listener.Positive (codes)
variable {f : Func} {body : Raw.Block} {z : Shutdown.Spans} {fd : Int} {cap total i n : Nat}
    {j u : Signal.Joint} {now : Nat} {k : Signal.Choice} {yes : Bool} {w : Mutex.Start}
    {xs : List Nat} {ks : List Turn}

theorem primary (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (hit : Signal.step p worker (clock level minimum slice j)
      (PoolCounter.installed p service level minimum slice worker caller o) j k = some u)
    (main : Signal.slot k = 1) :
    Lower p f body z fd cap total j i u := by
  cases k with
  | select a yes =>
    change a = 1 at main
    subst a
    exact select h src wide valid hit
  | signal a =>
    have sent := Signal.signalled hit
    exact False.elim (sent.worker main)
  | park => exact sleep h src wide hit
  | wake => exact wake h src wide hit

theorem other {d : Raw.Budget} (h : Watch p f body z fd cap total j i)
    (low : 1 < j.pool.tasks.next) (ev : Signal.Event p worker d m j k u)
    (off : Signal.slot k ≠ 1) :
    Watch p f body z fd cap total u i ∧ credit u.main ≤ credit j.main + 4 := by
  obtain ⟨running,v,live,late,phase⟩ := h
  cases ev with
  | select same _ _ fire =>
    obtain ⟨_,keep|⟨_,_,_,bad⟩⟩ := Duration.frame low (Ne.symm off) fire
    · exact ⟨⟨by rw [same,running],v,keep.trans live,late,phase⟩,by rw [same];omega⟩
    rw [live] at bad
    cases bad
  | signal notice =>
    obtain ⟨cancelled,upper⟩ := unpark j.main
    have same : u.pool.tasks.read 1 = some (.live 10 v) := by
      rw [notice.after]
      simp [Signal.done,Tasks.Table.put,Ne.symm notice.worker,live]
    rw [← notice.wake] at cancelled upper
    exact ⟨⟨cancelled.trans running,v,same,late,phase⟩,upper⟩
  | park | wake => exact False.elim (off rfl)

#print axioms primary
#print axioms other
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
