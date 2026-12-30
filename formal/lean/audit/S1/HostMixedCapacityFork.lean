import HostMixedCapacityResponse

/-! On a successful read the parent runs one more turn to
    issue the worker. The full machine must then be safe on
    both possible scheduler replies. Use the original action
    whenever the launch checker has no result. -/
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

abbrev control (p : Schema.Program) (level minimum slice : Nat)
    (worker b : Raw.Budget) (o : Heap.Oracle) (m : Mutex.Machine) :=
  machine p b o (install p level minimum slice worker m)

abbrev attempt (p : Schema.Program) (level minimum slice : Nat) (a : Mutex.Start) :=
  Listener.Configured.receive p (time level minimum slice a) a

theorem Waiting.dispatch (ready : Waiting p level a) :
    (control p level minimum slice worker b o m).dispatch a =
      match attempt p level minimum slice a with
      | some (_,v,_) => .next v
      | none => m.dispatch a := by
  unfold control
  rw [Listener.transparent ready.current,Listener.Configured.ordinary ready.outside]
  have skip : send p (time level minimum slice a) worker a = none := by
    cases hit : send p (time level minimum slice a) worker a with
    | none => rfl
    | some pair =>
      obtain ⟨v,c⟩ := pair
      have copy := (Listener.Configured.sent hit).copy
      rw [ready.ordinary] at copy
      contradiction
  simp only [Listener.Configured.service,skip,Nat.not_lt.mpr ready.late,if_false]
  unfold attempt
  cases Listener.Configured.receive p (time level minimum slice a) a <;> rfl

theorem offer (late : 38 ≤ v.ctrl.ticks) (copy : sharedCopy v = true) :
    (control p level minimum slice worker b o m).dispatch v =
      match send p (time level minimum slice v) worker v with
      | some (w,c) => .spawn 14 c (Mutex.Accept.back w)
      | none => m.dispatch v := by
  unfold control
  rw [Listener.transparent (Listener.copyClear copy),
    Listener.Configured.ordinary (away (copyAway copy))]
  simp only [Listener.Configured.service,Listener.Configured.copied copy,Nat.not_lt.mpr late,if_false]
  cases send p (time level minimum slice v) worker v <;> rfl

def branches (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m d : Mutex.Machine) (s : Mutex.Table) (v : Mutex.Start) : Prop :=
  let budget := time level minimum slice v
  match send p budget worker v with
  | some (w,c) =>
    Listener.Configured.Dispatches p budget worker v w c ∧
      Offset.Alone.Safe d (.running (Tasks.Selection.fork s 1 10 14 c (Mutex.Accept.back w) false)) ∧
      Offset.Alone.Safe d (.running (Tasks.Selection.fork s 1 10 14 c (Mutex.Accept.back w) true))
  | none => Enabled d s (m.dispatch v)

theorem issued (only : Only s v) (late : 38 ≤ v.ctrl.ticks) (copy : sharedCopy v = true) :
    let d := control p level minimum slice worker b o m
    Offset.Alone.Safe d (.running s) ↔ branches p level minimum slice worker m d s v := by
  intro d
  refine (only.enabled (m := d)).trans ?_
  unfold branches d
  dsimp only
  rw [offer late copy]
  cases hit : send p (time level minimum slice v) worker v with
  | none => rfl
  | some pair =>
    obtain ⟨w,c⟩ := pair
    dsimp only
    rw [and_iff_right (Listener.Configured.sent hit)]
    exact Offset.Alone.fork

#print axioms Waiting.dispatch
#print axioms offer
#print axioms issued
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
