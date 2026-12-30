import HostMixedShutdownJointInterruptHandlers

/-! Every live slot supplies a real firing. Inverting an arbitrary
    scheduler selection preserves the invariant or returns zero.
    Hence every finite task prefix is fault free and has progress. -/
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

theorem fromSleep (live : j.pool.tasks.read 1 = some (.live tag v))
    (hit : Signal.sleep p b j now = some u) : tag = 10 ∧ Again.atPC v = 72 := by
  unfold Signal.sleep at hit
  split at hit <;> try contradiction
  rename_i q slot
  cases Option.some.inj (slot.symm.trans live)
  obtain ⟨⟨_,_⟩,used,_⟩ := Option.bind_eq_some_iff.mp hit
  simp only [Listener.Positive.sleep,Option.bind_eq_bind,Option.bind_eq_some_iff] at used
  obtain ⟨_,_,_,got,_⟩ := used
  exact ⟨rfl,(selected got).2.1⟩

theorem Closed.handles (h : Closed p level minimum slice worker m K)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (good : K j) (live : j.pool.tasks.read i = some (.live tag v)) :
    Handles K (driver p level minimum slice worker m) j.pool i tag v := by
  have answer := (h.ready j good).1 i tag v live
  simp only [Signal.Tree.answered,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,List.all_eq_true] at answer
  rcases answer with ((off|⟨rfl,(stop|park)|wake⟩)|posted)|all
  · have wait := (Signal.Tree.dormant (p := p) (m := m) (b := worker)
      (d := clock level minimum slice j) off).2.1
    rw [(h.active j good).1] at wait
    contradiction
  · exact handlesExit live stop
  · obtain ⟨_,hit⟩ := park
    obtain ⟨rfl,site⟩ := fromSleep live hit
    exact h.atReply good live site
  · obtain ⟨_,hit⟩ := wake
    obtain ⟨_,_,_,_,got,_⟩ := Signal.resumed hit
    rw [(h.active j good).2.1] at got
    contradiction
  · obtain ⟨_,hit⟩ := posted
    exact h.atPost good live hit
  have mem : false ∈ Listener.Segments.grants (m.dispatch v) := by
    cases m.dispatch v <;> simp [Listener.Segments.grants]
  obtain ⟨_,hit⟩ := all false mem
  exact h.atOrdinary good origin law live hit

theorem Closed.scheduled (h : Closed p level minimum slice worker m K)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (good : K j)
    (path : Tasks.Reachable (driver p level minimum slice worker m) (.running j.pool) z) :
    Result K z := by
  induction path with
  | refl => exact .inr ⟨j,good,rfl⟩
  | step _ move ih =>
    rcases ih with rfl|⟨_,current,rfl⟩
    · cases move
    cases move with
    | schedule live fire => exact (h.handles origin law current live).2 _ fire

theorem Closed.safety (h : Closed p level minimum slice worker m K)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (good : K j) :
    Offset.Alone.Safe (driver p level minimum slice worker m) (.running j.pool) := by
  intro z path
  rcases h.scheduled origin law good path with rfl|⟨u,current,rfl⟩
  · exact ⟨(by intro why eq; cases eq),by intro r eq; cases eq⟩
  obtain ⟨_,paid⟩ := h.paid u current
  obtain ⟨_,live⟩ := paid.rows.parent
  obtain ⟨_,fire⟩ := (h.handles origin law current live).1
  exact ⟨(by intro why eq; cases eq),fun _ _ => ⟨_,.schedule live fire⟩⟩

#print axioms fromSleep
#print axioms Closed.handles
#print axioms Closed.scheduled
#print axioms Closed.safety
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
