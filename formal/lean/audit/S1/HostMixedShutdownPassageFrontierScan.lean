import HostMixedShutdownPassageFrontierRuntime
import HostMixedShutdownPublicationScan

/-! A passing finite scan proves the adjusted task driver safe.
    The ordinary driver retains its own projection boundary. -/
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

theorem scanned (h : Publication.Prepared p req service minimum slice worker v)
    (pass : Publication.scan p req service minimum slice worker n v = true) :
    Test p req service minimum slice worker v := by
  intro grant z setup
  have ready := (h.scanned pass).2.2.1.mpr grant
  obtain ⟨u,slots,_,pre,_⟩ := h
  cases Option.some.inj (slots.symm.trans setup)
  have chain := pre.path
  simp only [grant,if_true] at chain
  simp only [Publication.scan,grant,if_true,slots,Option.any_some,Bool.and_eq_true] at pass
  have pos := positive (fastEnough pass.1)
  exact ⟨fun zero => (Nat.ne_of_gt pos zero).elim,(chain.all installed).mp ready⟩

theorem finite (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (pass : ∀ v, Dispatch.start p req = .handoff v →
      Publication.scan p req service minimum slice worker n v = true) :
    Runtime p req (Interrupt.serviceAt p service req.budget.depth minimum slice worker)
      (Dispatch.read bs req) :=
  runtime source ok id args depth same fun v hit =>
    scanned (Publication.handoff source ok id args depth same hit) (pass v hit)

theorem prefixes (source : checked p worker slice = true)
    (wide : 19 ≤ slice)
    (checks : Publication.granted req service v = true →
      ∀ z, readSetup p req v = some z →
      ∀ n, before p req.budget.depth minimum slice worker
        (model p req service req.budget.depth minimum slice worker)
        n (idle (Counter.launch v z.job z.body)) = true) :
    Test p req service minimum slice worker v := by
  intro yes z setup
  have code : Duration.layout p = true := by
    simp only [checked,Bool.and_eq_true] at source
    exact source.1.2
  have entry : Duration.clearEntry p = true := by
    simp only [checked,Bool.and_eq_true] at source
    exact source.2
  have all := (unbounded installed (rules code entry) (Passage.paid v z.job z.body)
    (level := req.budget.depth) (minimum := minimum) (slice := slice)
    (j := idle (Counter.launch v z.job z.body))).mp (checks yes z setup)
  exact ⟨fun _ => by omega,all⟩

#print axioms scanned
#print axioms finite
#print axioms prefixes
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
