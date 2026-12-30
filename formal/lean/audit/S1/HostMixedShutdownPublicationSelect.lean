import HostMixedShutdownPassagePublished

/-! Before a worker exists, neither a wake nor a scheduler choice
    can bypass one of the publication instructions. A failed
    publication ends at a regular nonzero listener return. -/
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

def idle (s : Mutex.Table) : Signal.Joint := ⟨s,{id := 1}⟩

def Sole (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (s : Mutex.Table) (out : Option Mutex.Table) :=
  ∃ v, Only s v ∧ Again.atPC v ≠ 72 ∧
    ∀ grant, Signal.select p worker m s 1 10 v grant = out

theorem Sole.only {out : Option Mutex.Table} (h : Sole p worker m s out)
    (law : Signal.Origins p worker m)
    (hit : Signal.step p worker d m (idle s) k = some u) :
    ∃ t, out = some t ∧ u = idle t ∧ Signal.slot k = 1 := by
  obtain ⟨v,one,away,select⟩ := h
  have ev := Signal.taken law hit
  cases k with
  | select i grant =>
    by_cases main : i = 1
    · subst i
      have ok : Signal.available (idle s) 1 v = true := by
        simp [Signal.available,idle,show Raw.Full.place Raw.machine v.ctrl.live.stack ≠ 72 from away]
      change Signal.turn p worker m (idle s) 1 grant = some u at hit
      simp only [Signal.turn,show (idle s).pool.tasks.read 1 = _ from one.1,
        Option.bind_eq_bind,ok,guard,if_true] at hit
      have used : Signal.select p worker m (idle s).pool 1 10 v grant = out := select grant
      rw [used] at hit
      cases out with
      | none => cases hit
      | some t => cases hit;exact ⟨t,rfl,rfl,rfl⟩
    cases ev with
    | select _ live _ _ =>
      rw [show (idle s).pool.tasks.read i = none from one.2 i main] at live
      contradiction
  | signal i =>
    have notice := Signal.signalled hit
    obtain ⟨_,_,_,_,live,_⟩ := notice.issued
    rw [show (idle s).pool.tasks.read i = none from one.2 i notice.worker] at live
    contradiction
  | park now =>
    cases Signal.slept hit with
    | blocked who seen _ _ =>
      cases Option.some.inj (one.1.symm.trans who)
      exact False.elim (away (parkPC seen))
    | cancelled who _ again | early who _ _ again =>
      cases Option.some.inj (one.1.symm.trans who)
      exact False.elim (away (retryPC again))
  | wake =>
    obtain ⟨_,_,_,_,sent,_⟩ := Signal.resumed hit
    contradiction

theorem Sole.moves (h : Sole p worker m s (some t)) (grant : Bool) :
    Signal.turn p worker m (idle s) 1 grant = some (idle t) := by
  obtain ⟨v,one,away,select⟩ := h
  have ok : Signal.available (idle s) 1 v = true := by
    simp [Signal.available,idle,show Raw.Full.place Raw.machine v.ctrl.live.stack ≠ 72 from away]
  change Signal.turn p worker m (idle s) 1 grant = _
  have used : Signal.select p worker m (idle s).pool 1 10 v grant = some t := select grant
  simp only [Signal.turn,show (idle s).pool.tasks.read 1 = _ from one.1,
    Option.bind_eq_bind,Option.bind_some,ok,guard,if_true,used]
  rfl

theorem Sole.ready (h : Sole p worker m s (some t)) :
    Signal.Tree.Ready p worker d m (idle s) := by
  refine ⟨?_,.inr ⟨.select 1 false,idle t,h.moves false⟩⟩
  intro i tag a live
  have turns := h.moves
  obtain ⟨v,one,_,_⟩ := h
  by_cases main : i = 1
  · subst i
    cases Option.some.inj (one.1.symm.trans live)
    simp [Signal.Tree.answered,turns]
  rw [show (idle s).pool.tasks.read i = none from one.2 i main] at live
  contradiction

#print axioms Sole.only
#print axioms Sole.moves
#print axioms Sole.ready
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
