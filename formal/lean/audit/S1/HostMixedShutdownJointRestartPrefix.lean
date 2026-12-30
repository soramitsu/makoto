import HostMixedShutdownJointRestartSafe

/-! Only the first visit to the park site needs source evidence.
    Before that visit, a prefix consists exclusively of ordinary
    selections and worker notifications. Later visits inherit the
    full shutdown invariant including the counter. -/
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

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

def Away (j : Signal.Joint) :=
  ∀ v, j.pool.tasks.read 1 = some (.live 10 v) → Again.atPC v ≠ 72

inductive Front (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (v : Mutex.Start) : Signal.Joint → Prop where
  | start : Front p worker m v (Signal.fresh v)
  | turn {j u : Signal.Joint} {i : Nat} {yes : Bool}
      (prior : Front p worker m v j) (off : Away j)
      (hit : Signal.turn p worker m j i yes = some u) : Front p worker m v u
  | post {j u : Signal.Joint} {i : Nat}
      (prior : Front p worker m v j) (off : Away j)
      (hit : Signal.notify p worker m j i = some u) : Front p worker m v u

def First (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) (v : Mutex.Start) :=
  ∀ j, Front p worker m v j →
    ∀ w, j.pool.tasks.read 1 = some (.live 10 w) → Again.atPC w = 72 → Settled p j

theorem Front.before (prior : Front p worker m v j) (off : Away j)
    (hit : Signal.step p worker b m j k = some u) : Front p worker m v u := by
  cases k with
  | select => exact .turn prior off hit
  | signal => exact .post prior off hit
  | park tick =>
    change Signal.sleep p b j tick = some u at hit
    unfold Signal.sleep at hit
    split at hit <;> try contradiction
    rename_i q live
    obtain ⟨⟨_,_⟩,slept,_⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Listener.Positive.sleep,Option.bind_eq_bind,Option.bind_eq_some_iff] at slept
    obtain ⟨_,_,_,parked,_⟩ := slept
    exact (off q live (selected parked).2.1).elim
  | wake =>
    change Signal.resume p b j = some u at hit
    unfold Signal.resume at hit
    split at hit <;> try contradiction
    rename_i q live
    obtain ⟨⟨_,_⟩,woke,_⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Listener.Positive.wake,Option.bind_eq_bind,Option.bind_eq_some_iff] at woke
    obtain ⟨_,_,_,_,_,awake,_⟩ := woke
    obtain ⟨_,parked⟩ := Option.isSome_iff_exists.mp (requested awake)
    exact (off q live (selected parked).2.1).elim

theorem First.advance (first : First p worker system v)
    (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (paid : Signal.Paid p worker j.pool xs) (prior : Front p worker system v j)
    (path : replay p level minimum slice worker system j ks = some (u,n)) :
    Front p worker system v u ∨ Settled p u := by
  induction ks generalizing j n xs with
  | nil => cases path; exact .inl prior
  | cons head more ih =>
    by_cases off : Away j
    · obtain ⟨now,k⟩ := head
      simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at path
      obtain ⟨_,go,_,_,tail,rfl,rfl⟩ := path
      exact ih ((moved go installed).paid (rules code entry) paid).1 (prior.before off go) tail
    simp only [Away,Classical.not_forall] at off
    obtain ⟨w,live,pc⟩ := off
    exact .inr (kept (first _ prior w live (Classical.byContradiction pc)) wide code entry paid path)

theorem First.reached (first : First p worker system v)
    (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true) :
    Reached p level minimum slice worker system v := by
  intro ks j n path w live pc
  rcases first.advance wide code entry (Signal.initial p worker v) .start path with front|stop
  · exact first _ front w live pc
  exact stop

#print axioms Front.before
#print axioms First.advance
#print axioms First.reached
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
