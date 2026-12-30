import HostMixedShutdownPublicationScan

/-! Any infinite dynamic-clock replay from the source requires two
    grants and either a zero cap or a permanently failing accept
    suffix. The ceiling follows from the actual capacity reader. -/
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

variable {bs : List UInt8} {z : Setup}

theorem bounded (source : echo bs = some p) (ok : checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (hit : Dispatch.start p req = .handoff v) (seen : readSetup p req v = some z) :
    z.cap ≤ EchoCounter.ceiling := by
  simp only [checked,Bool.and_eq_true] at ok
  have bound : TracePrefix.Covers (fun u => ∃ s, readSetup p req u = some s ∧
      s.cap ≤ EchoCounter.ceiling) (Dispatch.start p req) := by
    apply TracePrefix.start source ok.1.1 id args depth
    intro r x q addr cap ctx good y filled _ time _
    obtain ⟨job,mk,_⟩ := opening (level := 0) (minimum := 0) (service := req)
      ctx ok.2 ok.1.2 id rfl good filled time
    exact ⟨_,readSlots ctx ok.2 mk,ctx.frame.bound⟩
  rw [hit,TracePrefix.Covers] at bound
  obtain ⟨_,other,cap⟩ := bound
  cases Option.some.inj (seen.symm.trans other)
  exact cap

theorem infinite (source : echo bs = some p) (ok : checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth) (hit : Dispatch.start p req = .handoff v)
    (endless : Infinite p req.budget.depth minimum slice worker
      (model p req service req.budget.depth minimum slice worker) (Signal.fresh v)) :
    granted req service v = true ∧ ∃ z, readSetup p req v = some z ∧
      (z.cap = 0 ∨ ∃ i, ∀ k, EchoParent.status (Passage.skip k (Passage.skip i v.data.host.tape))
        (EchoParent.acceptSite z.fd) < 0) := by
  obtain ⟨z,seen,_,_,proof⟩ := handoff (minimum := minimum) source ok id args depth same hit
  cases yes : granted req service v with
  | false =>
    simp only [Verdict,yes,Bool.false_eq_true,if_false] at proof
    exact False.elim (proof.2.2.2.2 endless)
  | true =>
    refine ⟨rfl,z,seen,?_⟩
    by_cases zero : z.cap = 0
    · exact .inl zero
    simp only [Verdict,yes,if_true] at proof
    have no : ¬ Passage.Recurring z.fd v.data.host.tape := by
      intro freq
      have ceil := bounded source ok id args depth hit seen
      obtain ⟨n,test⟩ := Passage.consume (total := 0) (n := z.cap)
        (Nat.pos_of_ne_zero zero) ceil freq (by omega)
      exact (proof n test).2.2.1 endless
    obtain ⟨i,failed⟩ := Classical.not_forall.mp no
    exact .inr ⟨i,fun k => Int.lt_of_not_ge (fun good => failed ⟨k,good⟩)⟩

#print axioms bounded
#print axioms infinite
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
