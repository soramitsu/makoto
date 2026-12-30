import HostMixedShutdownDrainDepth

/-! A listener reached by the actual joint replay cannot be
    cancelled by a select, notification, park or wake. Recover both
    that fact and its remaining worker credits from the replay. -/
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

theorem cancellation {d : Raw.Budget} (ev : Signal.Event p worker d m j k u) :
    u.main.cancelled = j.main.cancelled := by
  cases ev with
  | select same _ _ _ => rw [same]
  | signal notice => rw [notice.wake]; exact (unpark j.main).1
  | park _ slept => cases slept <;> rfl
  | wake => rfl

theorem unchanged (run : Run p level minimum slice worker m j ks u n) :
    u.main.cancelled = j.main.cancelled := by
  induction run with
  | nil => rfl
  | cons first _ ih => exact ih.trans (cancellation first)

theorem reached (h : Ready p f body z w fd cap total) (src : Layout p f body z)
    (late : 38 ≤ w.ctrl.ticks) (live : j.pool.tasks.read 1 = some (.live 10 w))
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) ks = some (j,n)) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let bound := remaining worker j (ks.map slot) 3 + 1
    Height p level minimum slice worker m j bound ∧ ¬ Infinite p level minimum slice worker m j ∧
      (complete p level minimum slice worker m bound j = true ↔
        before p level minimum slice worker m bound j = true) ∧
      (complete p level minimum slice worker m bound j = true ↔
        AllReady p level minimum slice worker m j) := by
  intro m bound
  have run := recorded installed hit
  have watch : Watch p f body z fd cap total j 3 :=
    ⟨unchanged run,w,live,late,.poll h⟩
  have paid := (run.paid (rules code entry) (Signal.initial p worker v)).1
  rw [List.nil_append] at paid
  exact checkDepth watch src wide valid code entry paid

#print axioms cancellation
#print axioms unchanged
#print axioms reached
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
