import HostMixedShutdownJointInterruptSource
import HostMixedShutdownJointInterruptRace

/-! A finite witness for an actual task path uses just the selected
    schedule. Check both continuations at each visited park instead of
    assuming the all-prefix invariant needed for universal safety. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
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

variable {K : Signal.Joint → Prop}

def prepared (p : Schema.Program) (level minimum slice : Nat) (j : Signal.Joint) :=
  match j.pool.tasks.read 1 with
  | some (.live 10 v) =>
    if Again.atPC v = 72 then
      let run := Listener.Positive.awake p (time level minimum slice v) v
      (run codes.ok).isSome && (run codes.cancelled).isSome
    else true
  | _ => true

theorem supports (ok : prepared p level minimum slice j = true) :
    Prepared p level minimum slice j := by
  intro v live pc x reply
  simp only [prepared,live,pc,if_true,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  rcases reply with rfl|rfl
  · exact ok.1
  exact ok.2

def trace (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) : Signal.Joint → List Turn → Option Signal.Joint
  | j,[] => some j
  | j,(now,k)::ks => do
    guard (prepared p level minimum slice j)
    let u ← step p level minimum slice worker m j now k
    trace p level minimum slice worker m u ks

theorem traced (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (hit : trace p level minimum slice worker m j ks = some u) :
    Tasks.Reachable (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) ∧
      ∃ n, replay p level minimum slice worker m j ks = some (u,n) := by
  induction ks generalizing j xs with
  | nil =>
    cases hit
    exact ⟨.refl,0,rfl⟩
  | cons first more ih =>
    obtain ⟨now,k⟩ := first
    simp only [trace,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    obtain ⟨_,ok,v,go,rest⟩ := hit
    obtain ⟨next,n,run⟩ := ih ((moved go origin).paid law paid).1 rest
    refine ⟨?_,increments m j (route j now k)+n,?_⟩
    · rcases projected origin law paid (supports ok) go with ⟨same,_⟩|fire
      · rw [← same]; exact next
      exact prepend fire next
    simp only [replay,go,Option.bind_eq_bind,Option.bind_some,run]
    rfl

def finish (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (ks : List Turn) : Option Signal.Joint := do
  guard (Duration.layout p && Duration.clearEntry p && req.fid == 10)
  let .handoff v := Dispatch.start p req | none
  let m := Projection.model p req service minimum slice worker
  let u ← trace p req.budget.depth minimum slice worker m (Signal.fresh v) ks
  guard (Signal.zero p (clock req.budget.depth minimum slice u) m u)
  return u

theorem finished (hit : finish p req service minimum slice worker ks = some u) :
    ∃ v, Dispatch.start p req = .handoff v ∧
      let m := Constructor.machine p req.budget req.oracle
        (serviceAt p service req.budget.depth minimum slice worker)
      Tasks.Reachable m (Tasks.initial req.fid v) (.running u.pool) ∧
      Tasks.Step m (.running u.pool) (.exit (number 0 .U8)) := by
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq] at hit
  obtain ⟨_,⟨⟨code,entry⟩,id⟩,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i v hand
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,run,_,zero,rfl⟩ := hit
  simp only [id,serviceAt,through]
  obtain ⟨path,_⟩ := traced installed (rules code entry) (Signal.initial p worker v) run
  obtain ⟨_,_,_,live,_⟩ := (Signal.returns zero).2.1
  refine ⟨v,hand,path,.schedule live ?_⟩
  erw [atExit (worker := worker) live zero]
  exact .exit rfl

#print axioms supports
#print axioms traced
#print axioms finished
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
