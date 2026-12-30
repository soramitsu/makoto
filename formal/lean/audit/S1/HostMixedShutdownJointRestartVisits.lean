import HostMixedShutdownJointRestart

/-! Enumerate the seeds obtained after any finite number of host
    returns. Only the source replay and checked return define a new
    seed. The definition does not mention safety or readiness. The
    trace of selected slots includes a charge for each host answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

def reset (j : Signal.Joint) (w : Mutex.Start) : Signal.Joint :=
  ⟨j.pool.resume 1 10 w,{id := 1}⟩

inductive Visit (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) : Signal.Joint → List Nat → Prop where
  | start : Visit p level minimum slice worker m v (Signal.fresh v) []
  | answer {j u : Signal.Joint} {xs : List Nat} {ks : List Turn} {n : Nat}
      {w r : Mutex.Start} {x : Raw.Full.Value}
      (prior : Visit p level minimum slice worker m v j xs)
      (path : replay p level minimum slice worker m j ks = some (u,n))
      (live : u.pool.tasks.read 1 = some (.live 10 w)) (pc : Again.atPC w = 72)
      (reply : Reply x)
      (awake : Listener.Positive.awake p (time level minimum slice w) w x = some r) :
      Visit p level minimum slice worker m v (reset u r) (xs ++ ks.map slot ++ [1])

def Reached (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) :=
  ∀ ks j n, replay p level minimum slice worker m (Signal.fresh v) ks = some (j,n) →
    ∀ w, j.pool.tasks.read 1 = some (.live 10 w) → Again.atPC w = 72 → Settled p j

def AtPoll (p : Schema.Program) (j : Signal.Joint) :=
  PoolCounter.Valid j.pool ∧ ∃ f body sp fd cap total, Layout p f body sp ∧ Watch p f body sp fd cap total j 3

theorem kept (settled : Settled p j) (wide : 4 ≤ slice)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (paid : Signal.Paid p worker j.pool xs)
    (path : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,n)) :
    Settled p u := by
  induction ks generalizing j n xs with
  | nil => cases path; exact settled
  | cons first rest ih =>
    obtain ⟨now,k⟩ := first
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at path
    obtain ⟨_,go,_,_,tail,rfl,rfl⟩ := path
    exact ih (settled.kept wide code entry paid go)
      ((moved go installed).paid (rules code entry) paid).1 tail

theorem resumePoll (settled : Settled p j) (wide : 4 ≤ slice)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (pc : Again.atPC v = 72)
    (reply : Reply x)
    (awake : Listener.Positive.awake p (time level minimum slice v) v x = some w) :
    AtPoll p (reset j w) := by
  obtain ⟨valid,_,_,_,_,_,_,_,src,watch⟩ := settled
  obtain ⟨_,ret,keep⟩ := again watch src wide live pc reply level minimum
  cases Option.some.inj (ret.awake.symm.trans awake)
  exact ⟨valid.same rfl,_,_,_,_,_,_,src,keep _ rfl⟩

#print axioms kept
#print axioms resumePoll
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
