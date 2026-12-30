import HostTaskClockRenewListener
import HostTaskClockBranches

/-! The two enabled tasks have distinct remaining clocks. Show both
    first moves for every adequate slice. Retain each entire suffix,
    including schedules that let the same task run again. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept
open Transcript.Startup (After JobSafe shift)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {minimum slice : Nat} {z : Delivery} {y : PoolState emptyObs}
    {k : Option Tasks.TaskId → Mutex.Start} {tag : Nat} {child : Mutex.Start}

theorem renewedSpawn (ok : (renew p a minimum slice worker).dispatch q = .spawn tag child k)
    (depth : a.budget.depth = root.budget.depth) :
    let budget := (recap a (allowedUntil minimum slice q)).budget
    tag = 14 ∧ Rounds.Born p q child ∧
    (∀ reply, (k reply).ctrl.ticks = q.ctrl.ticks + 5 ∧ (k reply).ctrl.ticks ≤ budget.steps) ∧
      ∃ v, k = Mutex.Accept.back v ∧ Visits p budget q EchoShared.launch v := by
  let req := recap a (allowedUntil minimum slice q)
  obtain ⟨_,decl,born,paid,_⟩ := selectedSpawn (p := p) (q := q) (a := req) (worker := worker) ok
  obtain ⟨v,back,steps,_⟩ := replaySpawn (p := p) (q := q) (a := req) (worker := worker) ok depth
  exact ⟨decl,born,paid,v,back,steps⟩

theorem Prepared.newOffer (h : Prepared bs p a s worker z) (size : 5 ≤ slice) (minimum : Nat) :
    (renew p a minimum slice worker).dispatch s.launch =
      .spawn 14 z.child (Mutex.Accept.back z.issued) := by
  have go := h.offerAt (allowedUntil minimum slice s.launch)
  have paid := (included s.launch minimum slice).2
  rw [h.ready.cost] at paid
  rw [if_pos (by omega)] at go
  exact go

theorem Prepared.newReply (h : Prepared bs p a s worker z) (size : 2 ≤ slice) (minimum : Nat) :
    (renew p a minimum slice worker).dispatch z.reply = .next z.parent := by
  have go := h.convertAt (allowedUntil minimum slice z.reply)
  have paid := (included z.reply minimum slice).2
  rw [h.cost] at paid
  rw [if_pos (by omega)] at go
  exact go

theorem Prepared.newMoves (h : Prepared bs p a s worker z) (size : 2 ≤ slice) :
    Tasks.Step (renew p a minimum slice worker) (.running (z.fork s)) y ↔
      y = .running ((z.fork s).resume 1 10 z.parent) ∨
      y = .running ((z.fork s).resume 2 14 z.service) := by
  have right : (renew p a minimum slice worker).dispatch z.child = .next z.service :=
    (h.workerStep (allowedUntil minimum slice z.child)).1
  exact Choices.firstSteps ((z.pair s).row (h.newReply size _) right)

def duties (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Setup)
    (worker : Raw.Budget) (z : Delivery) (minimum slice : Nat) : Prop :=
  let m := renew p a minimum slice worker
  let safe := fun r => After m (.running r) (JobSafe m)
  safe (resultPool s.before z.issued z.child false) ∧
  safe ((z.fork s).resume 1 10 z.parent) ∧ safe ((z.fork s).resume 2 14 z.service)

theorem Prepared.dutiesIff (h : Prepared bs p a s worker z)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (size : 5 ≤ slice) :
    Clear p a s minimum slice worker ↔ duties p a s worker z minimum slice := by
  obtain ⟨joint,slots⟩ := Transcript.Startup.Guard.atLaunch h.ready valid
  have right := Transcript.Startup.Guard.noReports (renewRules p a minimum slice worker) joint slots
  have offer := s.alone.row (h.newOffer size minimum)
  have both := twoChoices (fun _ => Choices.forkStep offer)
  exact right.symm.trans (both.trans (and_congr Iff.rfl
    (twoChoices (fun _ => h.newMoves (by omega)))))


#print axioms renewedSpawn
#print axioms Prepared.newOffer
#print axioms Prepared.newReply
#print axioms Prepared.newMoves
#print axioms Prepared.dutiesIff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
