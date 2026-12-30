import HostMixedShutdownWorkerThree

/-! Enumerate the possible arrivals at the atomic increment.
    The depth bounds the number of completed lock requests.
    Any missing lock or counter action leaves the route open. -/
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

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}


def arrivals (p : Schema.Program) (worker : Raw.Budget) :
    Nat → Mutex.Start → Option (List Continuous.Counter)
  | bound,w => do
    match ← locate p worker w with
    | .add i => return [← Continuous.counter p worker i w]
    | .retire => none
    | .lock i =>
      match bound with
      | 0 => none
      | k+1 =>
        let d ← Continuous.inspect p worker i w
        guard (d.request.id = 1)
        let a ← arrivals p worker k (Continuous.back d 21)
        let b ← arrivals p worker k (Continuous.back d 22)
        let c ← arrivals p worker k (Continuous.back d 23)
        return a ++ b ++ c
termination_by n _ => n

def Stops (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (rows : List Continuous.Counter) (y : Int) :=
  ∀ e ∈ rows, ∀ old, Raw.Data.inRange .U64 old = true →
    let after := e.k 35 (EchoCounter.word old)
    (y = 0 → m.dispatch after = .ret Raw.Full.unit) ∧
    (y = 1 → m.dispatch after = .fault .invalid ∧ (Signal.finish p worker after).isSome = true)

theorem allArrivals {rows : List Continuous.Counter} (law : Duration.ListenerRules p worker m)
    (waiter : y = 0 ∨ y = 1) (inside : Duration.InWorker w)
    (hit : arrivals p worker n w = some rows) (stop : Stops p worker m rows y) :
    Duty p worker m w := by
  induction n using Nat.strongRecOn generalizing w rows with
  | ind n ih =>
    rw [arrivals] at hit
    cases atSite : locate p worker w with
    | none => simp [atSite] at hit
    | some plan =>
      have go := law.later w inside
      rw [Rounds.action,atSite] at go
      cases plan with
      | retire => simp [atSite] at hit
      | add i =>
        cases add : Continuous.counter p worker i w with
        | none => simp [atSite,add] at hit
        | some e =>
          simp [atSite,add] at hit
          subst rows
          simp only [add] at go
          apply Duty.add go
          intro old valid
          have done := stop e (by simp) old valid
          rcases waiter with zero|one
          · exact .leave (done.1 zero)
          obtain ⟨bad,posted⟩ := done.2 one
          refine .signal bad ?_
          intro j i other id live
          unfold Signal.finish at posted
          cases sent : Signal.posted p worker (e.k 35 (EchoCounter.word old)) with
          | none => simp [sent] at posted
          | some result =>
            obtain ⟨c,v⟩ := result
            simp [sent] at posted
            obtain ⟨last,paid⟩ := Option.isSome_iff_exists.mp posted
            simp [Signal.notify,Signal.send,other,live,bad,id,sent,guard,paid]
      | lock i =>
        cases n with
        | zero => simp [atSite] at hit
        | succ k =>
          simp only [atSite,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
            pure,Option.some.injEq] at hit
          obtain ⟨d,found,_,one,a,la,b,lb,c,lc,rfl⟩ := hit
          have cell : d.request.id = 1 := by
            by_cases h : d.request.id = 1
            · exact h
            simp [guard,h] at one
          apply three found cell go
          · apply ih k (Nat.lt_succ_self k) (Duration.lockResume inside found 21) la
            exact fun e mem => stop e (by simp [mem])
          · apply ih k (Nat.lt_succ_self k) (Duration.lockResume inside found 22) lb
            exact fun e mem => stop e (by simp [mem])
          apply ih k (Nat.lt_succ_self k) (Duration.lockResume inside found 23) lc
          exact fun e mem => stop e (by simp [mem])

#print axioms allArrivals
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
