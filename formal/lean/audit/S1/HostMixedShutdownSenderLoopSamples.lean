import HostMixedShutdownSenderLoopPreserve
import HostMixedShutdownSenderFunded

/-! The actual argument list sets slot 2 to the requested count.
    The checked instruction sequence preserves it and advances the
    observed count for every sender activation and host tape. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}


open Continuous.Duration.SharedEntry.Walk
variable {outer : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {calls : Calls.State} {fd : Int} {buf : List Int} {code : Raw.Block}
    {io : HostLive.StaticFlow.Worker.IOState HostReserve.VC.Package.Echo.Parent.emptyObs}

theorem original (ok : valid p = true) (slot : p.fns[5]? = some f)
    (fn : f.body = some code) (cap : len ≤ bytes) :
    At p f (erase machine (Send.entered (Send.context saved outer inner j calls t) code))
      (Send.sending calls f t fd buf len io) h := by
  simp only [valid,slot,Option.any_some,fn,Bool.and_eq_true] at ok
  refine ⟨slot,?_,.start,?_,.start rfl cap⟩
  · exact ⟨_,_,rfl,rfl⟩
  simp only [erase,Send.entered,eraseStart]
  exact .next (flow ok.2) .done

theorem checked (actor : c.live.fid = 5) (atState : At p f c m h) :
    ∃ r, h.check p c m.calls.live.store a = some r := by
  obtain ⟨_,_,phase,shape,facts⟩ := atState
  unfold Watch.check
  generalize eq : c.live.stack = stack at shape ⊢
  cases shape with
  | done | top | body => exact ⟨_,rfl⟩
  | @next x y xs tail code rest =>
    cases xs with
    | nil => exact ⟨_,rfl⟩
    | cons stmt more => simp only; split <;> exact ⟨_,rfl⟩
  | head good rest =>
    obtain ⟨n,len,prev,more,_,top,step,read⟩ := observed facts
    cases yes : a.condition
    · exact ⟨_,rfl⟩
    simp [actor,good.site,good.flag,top,read,step,guard]

theorem samples (ok : valid p = true) (slot : p.fns[5]? = some f)
    (fn : f.body = some code) (cap : len ≤ bytes) :
    Send.Samples p g b (Send.entered (Send.context saved outer inner j calls t) code)
      (Send.sending calls f t fd buf len io) h := by
  intro c m view past actor u a _
  exact checked actor (invariant (Bool.and_eq_true_iff.mp ok).1
    (original ok slot fn cap) past actor)

#print axioms original
#print axioms checked
#print axioms samples
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
