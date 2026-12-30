import HostMixedShutdownPublicationDecode
import HostMixedShutdownPassageFast

/-! Discharge both ordinary publication refusals before testing the
    cooperative tree. A granted launch needs a finite tape horizon.
    Ordinary safety at a park and worker fault exclusions remain
    precisely the projection boundary from that launch. -/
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

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

def scan (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (n : Nat) (v : Mutex.Start) : Bool :=
  if granted req service v then
    (readSetup p req v).any fun z =>
      Passage.fast z.fd z.cap n 0 v.data.host.tape &&
      complete p req.budget.depth minimum slice worker
        (model p req service req.budget.depth minimum slice worker)
        (Drain.depth worker (5*n+2)) (idle (Counter.launch v z.job z.body))
  else true

def pending (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) : Prop :=
  granted req service v = true →
    ∀ z, readSetup p req v = some z →
      Projection.Boundary p req.budget.depth minimum slice worker
        (model p req service req.budget.depth minimum slice worker)
        (idle (Counter.launch v z.job z.body))

def limit (req service : HostBox.Request emptyObs)
    (worker : Raw.Budget) (n : Nat) (v : Mutex.Start) :=
  if granted req service v then 6+Drain.depth worker (5*n+2) else cutoff req service v+1

theorem Prepared.scanned (h : Prepared p req service minimum slice worker v)
    (ok : scan p req service minimum slice worker n v = true) :
    let level := req.budget.depth
    let m := model p req service level minimum slice worker
    Height p level minimum slice worker m (Signal.fresh v) (limit req service worker n v) ∧
      ¬ Infinite p level minimum slice worker m (Signal.fresh v) ∧
      (AllReady p level minimum slice worker m (Signal.fresh v) ↔ granted req service v = true) ∧
      (Runtime p req (serving p service level minimum slice worker .resuming) (.handoff v) ↔
        pending p req service minimum slice worker v) := by
  intro level m
  obtain ⟨z,slot,_,_,verdict⟩ := h
  cases yes : granted req service v with
  | false =>
    simp only [Verdict,limit,pending,yes,Bool.false_eq_true,if_false,false_implies,
      iff_true,iff_false] at verdict ⊢
    exact ⟨verdict.2.2.2.1,verdict.2.2.2.2,verdict.2.2.1,verdict.1⟩
  | true =>
    simp only [scan,yes,if_true,slot,Option.any_some,Bool.and_eq_true] at ok
    simp only [Verdict,limit,pending,yes,if_true,iff_true,true_implies] at verdict ⊢
    obtain ⟨_,stop,endAt,_,all,after⟩ := verdict n (Passage.fastEnough ok.1)
    refine ⟨stop,endAt,all.mp ok.2,?_⟩
    refine (after ok.2).trans ⟨?_,fun cases => cases z slot⟩
    intro projected other hit
    cases Option.some.inj (slot.symm.trans hit)
    exact projected

variable {bs : List UInt8}

theorem runtime (source : echo bs = some p) (ok : checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (pass : ∀ v, Dispatch.start p req = .handoff v →
      scan p req service minimum slice worker n v = true) :
    Runtime p req (serving p service req.budget.depth minimum slice worker .resuming)
      (Dispatch.read bs req) ↔
    ∀ v, Dispatch.start p req = .handoff v → pending p req service minimum slice worker v := by
  have valid := dispatch (minimum := minimum) source ok id args depth same
  have decode := (Transcript.checked source).1
  simp only [Dispatch.read,EchoLock.decodeExact,decode]
  cases hit : Dispatch.start p req with
  | ordinary answer =>
    rw [hit] at valid
    refine ⟨fun _ _ h => by contradiction,fun _ => ?_⟩
    cases answer <;> exact valid
  | handoff v =>
    rw [hit] at valid
    change Prepared p req service minimum slice worker v at valid
    exact (valid.scanned (pass v hit)).2.2.2.trans
      ⟨fun pending _ h => by cases h; exact pending,fun cases => cases v rfl⟩

#print axioms Prepared.scanned
#print axioms runtime
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
