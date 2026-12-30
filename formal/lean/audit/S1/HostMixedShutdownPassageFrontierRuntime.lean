import HostMixedShutdownPassageFrontierRefusal
import HostMixedShutdownPublicationDecode

/-! Recover the startup witnesses directly from Echo decoding.
    On grants it suffices to check readiness of the published pool
    and the uncapped setup budget. Refusals require no replay. -/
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
open Publication (reader model idle readSetup)

variable {bs : List UInt8}

def Test (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) : Prop :=
  Publication.granted req service v = true →
    ∀ z, readSetup p req v = some z →
      (z.cap = 0 → v.ctrl.ticks + 29 ≤ max minimum (v.ctrl.ticks + 10 + slice)) ∧
      AllReady p req.budget.depth minimum slice worker
        (model p req service req.budget.depth minimum slice worker)
        (idle (Counter.launch v z.job z.body))

theorem guarded (ctx : Context p (reader req) r x q addr cap)
    (source : checked p worker slice = true) (lower : Minimum.checked p = true)
    (id : req.fid = 10) (depth : req.budget.depth = service.budget.depth)
    (good : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (pass : Test p req service minimum slice worker (Publication.listener req r x q addr y)) :
    Runtime p req (Interrupt.serviceAt p service req.budget.depth minimum slice worker)
      (.handoff (Publication.listener req r x q addr y)) := by
  let v := Publication.listener req r x q addr y
  obtain ⟨job,mk,pre⟩ := Publication.opening (level := req.budget.depth)
    (minimum := minimum) ctx source lower id depth good filled time
  obtain ⟨_,src,code,entry⟩ := observed ctx source
  have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) src.wide
  have chain := pre.path
  rw [Runtime,id]
  simp only [Interrupt.serviceAt,Interrupt.through]
  dsimp only at chain
  split at chain
  · rename_i yes
    obtain ⟨room,ready⟩ := pass yes _ (Publication.readSlots ctx source mk)
    have ticks : v.ctrl.ticks = (position r x q y).ticks := by
      unfold v Publication.listener
      split <;> rfl
    change cap = 0 → v.ctrl.ticks + 29 ≤ max minimum (v.ctrl.ticks + 10 + slice) at room
    rw [ticks] at room
    have valid := published (level := req.budget.depth) ctx source lower id depth good filled time room
    exact Interrupt.Restart.safety wide code entry (valid.reached wide code entry)
      ((chain.all installed).mpr ready)
  exact refusedSafety installed chain

theorem runtime (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (pass : ∀ v, Dispatch.start p req = .handoff v →
      Test p req service minimum slice worker v) :
    Runtime p req (Interrupt.serviceAt p service req.budget.depth minimum slice worker)
      (Dispatch.read bs req) := by
  simp only [Publication.checked,Bool.and_eq_true] at ok
  let d := Interrupt.serviceAt p service req.budget.depth minimum slice worker
  have valid : TracePrefix.Covers (fun v =>
      Test p req service minimum slice worker v → Runtime p req d (.handoff v))
      (Dispatch.start p req) := by
    apply TracePrefix.start source ok.1.1 id args depth
    intro r x q addr cap ctx good y filled _ time _
    exact guarded ctx ok.2 ok.1.2 id same good filled time
  simp only [Dispatch.read,EchoLock.decodeExact,(Transcript.checked source).1]
  cases hit : Dispatch.start p req with
  | ordinary answer =>
    rw [hit] at valid
    cases answer <;> exact valid
  | handoff v =>
    rw [hit] at valid
    exact valid (pass v hit)

#print axioms guarded
#print axioms runtime
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
