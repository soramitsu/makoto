import HostMixedShutdownPublicationChain

/-! Returning status 2 is a normal task exit. It cannot satisfy
    the cooperative tree's zero-return requirement. State the two
    properties separately and retain the actual exit instruction. -/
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

theorem Chain.byTurn {a : Nat} (h : Chain p worker m s n t) (law : Signal.Origins p worker m)
    (endAt : Passage.ByTurn p level minimum slice worker m (idle t) a) :
    Passage.ByTurn p level minimum slice worker m (idle s) (n+a) := by
  induction h with
  | done => simpa using endAt
  | more head tail ih =>
    intro ks u added hit many
    cases ks with
    | nil => simp at many
    | cons pair ks =>
      obtain ⟨now,k⟩ := pair
      simp only [Joint.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,first,_,cost,last,rfl,rfl⟩ := hit
      obtain ⟨_,same,rfl,main⟩ := head.only law first
      cases same
      rw [routeSlot] at main
      simp only [List.map_cons,List.count_cons,main,beq_self_eq_true,if_true] at many
      exact ih endAt _ _ _ last (by omega)

structure Denied (m : Mutex.Machine) (s : Mutex.Table) : Prop where
  returns : ∃ v, Only s v ∧ Again.atPC v ≠ 72 ∧ m.dispatch v = .ret (number 2 .U8)

theorem Denied.stop (h : Denied m s) : Sole p worker m s none := by
  obtain ⟨v,only,away,reply⟩ := h.returns
  refine ⟨v,only,away,fun g => ?_⟩
  rw [Signal.select,reply]
  rfl

theorem Denied.exit (h : Denied m s) :
    Tasks.Step m (.running s) (.exit (number 2 .U8)) := by
  obtain ⟨v,only,away,reply⟩ := h.returns
  rw [only.schedule,reply]
  exact .exit rfl

theorem Denied.nonzero (h : Denied m s) (law : Signal.Origins p worker m) :
    ¬ AllReady p level minimum slice worker m (idle s) ∧
      Height p level minimum slice worker m (idle s) 1 := by
  constructor
  · intro all
    rcases (all [] _ 0 rfl).2 with zero | ⟨k,u,go⟩
    · obtain ⟨v,one,_,reply⟩ := h.returns
      have step := one.schedule.mp (Signal.returns zero).2.2
      rw [reply] at step
      cases step
    obtain ⟨_,bad,_⟩ := h.stop.only law go
    contradiction
  intro ks u a hit
  cases ks with
  | nil => exact Nat.zero_lt_succ _
  | cons pair ks =>
    obtain ⟨now,k⟩ := pair
    rw [Joint.replay] at hit
    obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,bad,_⟩ := h.stop.only law first
    contradiction

def Refused (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (s : Mutex.Table) (n : Nat) :=
  ∃ t, Chain p worker m s n t ∧ Denied m t

theorem Refused.result (h : Refused p worker m s n) (law : Signal.Origins p worker m) :
    Tasks.Reachable m (.running s) (.exit (number 2 .U8)) ∧
      ¬ AllReady p level minimum slice worker m (idle s) ∧
      Height p level minimum slice worker m (idle s) (n+1) := by
  obtain ⟨t,path,endAt⟩ := h
  obtain ⟨no,bound⟩ := endAt.nonzero (level := level) (minimum := minimum) (slice := slice) law
  exact ⟨.step (path.steps law .refl) endAt.exit,mt (path.all law).mp no,
    path.height law (Nat.zero_lt_succ _) bound⟩

#print axioms Chain.byTurn
#print axioms Denied.stop
#print axioms Denied.exit
#print axioms Denied.nonzero
#print axioms Refused.result
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
