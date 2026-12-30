import HostMixedCapacityEnds

/-! Induct on each reachable state. A parent can keep
    receiving errors forever without satisfying any assumption
    that a successful accept must eventually arrive. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Response
open Listener.Configured (time received)
variable {v w c : Mutex.Start} {flag : Bool} {status : Int} {d : Mutex.Machine}
    {s : Mutex.Table} {i : Nat}

def OnPath (p : Schema.Program) (level minimum slice : Nat) (t : Mutex.Table)
    (a : Mutex.Start) (d : Mutex.Machine) (z : PoolState emptyObs) : Prop :=
  Offset.Alone.Safe d z ∨ ∃ n s v, Retry p level minimum slice t a n s v ∧ z = .running s

theorem invariant (ready : Waiting p level a) (only : Only t a)
    (duty : Ends p level minimum slice worker m (control p level minimum slice worker b o m) t a)
    {z : PoolState emptyObs}
    (reached : Tasks.Reachable (control p level minimum slice worker b o m) (.running t) z) :
    OnPath p level minimum slice t a (control p level minimum slice worker b o m) z := by
  induction reached with
  | refl => exact .inr ⟨_,_,_,.first,rfl⟩
  | step prior step ih =>
    rcases ih with safe | ⟨n,s,v,path,rfl⟩
    · exact .inl (later (.step .refl step) safe)
    obtain ⟨next,one,_⟩ := path.chain (b := b) (o := o) (worker := worker) (m := m) ready only
    by_cases more : ∃ w x, attempt p level minimum slice v = some (true,w,x)
    · obtain ⟨w,x,hit⟩ := more
      exact .inr ⟨_,_,_,.more path hit,(next.step one hit _).mp step⟩
    refine .inl (later (.step .refl step) ?_)
    exact (terminal next one (fun w x hit => more ⟨w,x,hit⟩)).mpr (duty n s v path)

theorem endpoints (ready : Waiting p level a) (only : Only t a) :
    let d := control p level minimum slice worker b o m
    Offset.Alone.Safe d (.running t) ↔ Ends p level minimum slice worker m d t a := by
  intro d
  refine ⟨necessary ready only,?_⟩
  intro duty z reached
  rcases invariant ready only duty reached with safe | ⟨n,s,v,path,rfl⟩
  · exact safe _ .refl
  obtain ⟨next,one,_⟩ := path.chain (b := b) (o := o) (worker := worker) (m := m) ready only
  by_cases more : ∃ w x, attempt p level minimum slice v = some (true,w,x)
  · obtain ⟨w,x,hit⟩ := more
    exact ⟨by simp,fun _ _ => ⟨_,(next.step one hit _).mpr rfl⟩⟩
  have safe : Offset.Alone.Safe d (.running s) :=
    (terminal next one (fun w x hit => more ⟨w,x,hit⟩)).mpr (duty n s v path)
  exact safe _ .refl

#print axioms invariant
#print axioms endpoints
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
