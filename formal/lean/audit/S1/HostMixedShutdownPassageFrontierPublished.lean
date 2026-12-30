import HostMixedShutdownPassageFrontierChain

/-! The first possible visit to PC 72 satisfies the drain
    invariant, including at depth two and on an uncapped tape.
    No positive accept, finite height or fairness is assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

variable {s t : Mutex.Table}
open Publication (reader listener model idle granted)

theorem parks (ctx : Context p (reader req) r x q addr cap)
    (source : checked p worker slice = true) (lower : Minimum.checked p = true)
    (id : req.fid = 10) (depth : req.budget.depth = service.budget.depth)
    (good : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (room : cap = 0 → (position r x q y).ticks + 29 ≤
      max minimum ((position r x q y).ticks + 10 + slice)) :
    let v := Publication.listener req r x q addr y
    let m := model p req service level minimum slice worker
    SafeParks p level minimum slice worker m (Signal.fresh v) := by
  intro v m
  obtain ⟨job,mk,pre⟩ :=
    Publication.opening (level := level) (minimum := minimum) ctx source lower id depth good filled time
  obtain ⟨_,src,code,entry⟩ := observed ctx source
  have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) src.wide
  have chain := pre.path
  dsimp only at chain
  split at chain
  · apply prepend chain installed
    let body := Decision.code r x q
    let j := idle (Counter.launch v job body)
    let a := Counter.parentAt v job body
    have live : j.pool.tasks.read 1 = some (.live 10 a) := rfl
    have prior : Signal.Paid p worker j.pool [] := Passage.paid v job body
    have valid : PoolCounter.Valid j.pool := ⟨0,PoolCounter.initial _ _ _⟩
    apply safeParks code entry wide prior rfl valid live
    intro n
    change Prefix p (model p req service level minimum slice worker)
      (parentAt (Publication.listener req r x q addr y) job (Decision.code r x q)) n
    by_cases two : req.budget.depth = 2
    · simp only [reader,Publication.listener,if_pos two] at ctx mk ⊢
      exact afterLower ctx source lower good filled two mk room n
    simp only [reader,Publication.listener,if_neg two] at ctx mk ⊢
    exact afterSetup ctx source lower good filled mk room n
  exact refused chain installed

theorem published (ctx : Context p (reader req) r x q addr cap)
    (source : checked p worker slice = true) (lower : Minimum.checked p = true)
    (id : req.fid = 10) (depth : req.budget.depth = service.budget.depth)
    (good : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (room : cap = 0 → (position r x q y).ticks + 29 ≤
      max minimum ((position r x q y).ticks + 10 + slice)) :
    First p worker (model p req service level minimum slice worker)
      (Publication.listener req r x q addr y) :=
  atStart (parks ctx source lower id depth good filled time room) installed

#print axioms parks
#print axioms published
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
