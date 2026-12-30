import HostMixedCapacityRetry

/-! Check the endpoints of every finite retry prefix. A
    detected read error continues deterministically. A successful
    read leaves just the two fork outcomes or launch fallback.
    A read miss retains the original service action. -/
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

def Finish (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m d : Mutex.Machine) (s : Mutex.Table) (v : Mutex.Start) : Prop :=
  (attempt p level minimum slice v = none → Enabled d s (m.dispatch v)) ∧
    ∀ w x, attempt p level minimum slice v = some (false,w,x) →
      branches p level minimum slice worker m d (s.resume 1 10 w) w

def Ends (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m d : Mutex.Machine) (t : Mutex.Table) (a : Mutex.Start) : Prop :=
  ∀ n s v, Retry p level minimum slice t a n s v →
    Finish p level minimum slice worker m d s v

theorem terminal (ready : Waiting p level v) (only : Only s v)
    (no : ∀ w x, attempt p level minimum slice v ≠ some (true,w,x)) :
    let d := control p level minimum slice worker b o m
    Offset.Alone.Safe d (.running s) ↔ Finish p level minimum slice worker m d s v := by
  intro d
  refine (only.enabled (m := d)).trans ?_
  unfold Finish d
  rw [ready.dispatch]
  cases hit : attempt p level minimum slice v with
  | none => simp
  | some triple =>
    obtain ⟨flag,w,x⟩ := triple
    cases flag with
    | true => exact False.elim (no _ _ hit)
    | false =>
      obtain ⟨late,copy,_⟩ := socket ready.late hit
      simp only [reduceCtorEq,false_implies,true_and,Option.some.injEq,Prod.mk.injEq,
        and_imp]
      refine (Offset.Alone.single .next (by intro _ one; cases one; rfl)).trans ?_
      refine (issued (only.resume w) late copy).trans ?_
      exact ⟨by rintro ok _ _ rfl rfl; exact ok,fun ok => ok w x rfl rfl⟩

theorem necessary (ready : Waiting p level a) (only : Only t a) :
    let d := control p level minimum slice worker b o m
    Offset.Alone.Safe d (.running t) → Ends p level minimum slice worker m d t a := by
  intro d safe n s v path
  obtain ⟨next,one,reached⟩ := path.chain (b := b) (o := o) (worker := worker) (m := m) ready only
  by_cases more : ∃ w x, attempt p level minimum slice v = some (true,w,x)
  · obtain ⟨w,x,hit⟩ := more
    simp [Finish,hit]
  exact (terminal next one (fun w x hit => more ⟨w,x,hit⟩)).mp (later reached safe)

#print axioms terminal
#print axioms necessary
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
