import HostTaskClockFirstCount

/-! Every schedule has exactly three possibilities after the
    first two post-admission moves. Either thread may take both
    turns. The two mixed orders reach the same task table. -/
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
open Transcript.Startup (After JobSafe)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {z : Delivery} {v : Mutex.Start} {minimum slice : Nat} {m : Mutex.Machine}
    {k : Raw.Full.Value → Mutex.Start} {r : Mutex.Table} {t : Choices.State}

def Delivery.twoParent (z : Delivery) (s : Setup) (v : Mutex.Start) :=
  ((z.fork s).resume 1 10 z.parent).resume 1 10 v

def Delivery.twoWorker (z : Delivery) (s : Setup) (k : Raw.Full.Value → Mutex.Start) :=
  counted ((z.fork s).resume 2 14 z.service) k

def triple (m : Mutex.Machine) (s : Setup) (z : Delivery) (v : Mutex.Start)
    (k : Raw.Full.Value → Mutex.Start) : Prop :=
  let safe := fun r => After m (.running r) (JobSafe m)
  safe (z.twoParent s v) ∧ safe (z.both s) ∧ safe (z.twoWorker s k)

theorem twoTurns (zero : s.count = EchoCounter.word 0)
    (child : m.dispatch z.child = .next z.service)
    (parent : m.dispatch z.reply = .next z.parent)
    (next : m.dispatch z.parent = .next v) (seen : increment m z = some k)
    (wrap : m.wrap 3 = AtomicWords.add) :
    (After m (.running ((z.fork s).resume 1 10 z.parent)) (JobSafe m) ∧
      After m (.running ((z.fork s).resume 2 14 z.service)) (JobSafe m)) ↔
      triple m s z v k := by
  have left := twoChoices (fun _ => Choices.firstSteps (((z.pair s).left z.parent).row next child))
  have right := twoChoices (fun _ => firstCount seen wrap zero parent)
  rw [left,right]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

def plans (m : Mutex.Machine) (s : Setup) (z : Delivery) (y : Denial) (v : Mutex.Start)
    (k : Raw.Full.Value → Mutex.Start) : Prop :=
  After m (.running (y.table s z)) (JobSafe m) ∧ triple m s z v k

theorem Denied.allTurns {y : Denial} (h : Denied bs p a s worker z y)
    (ok : admitted p z = some v) (size : 5 ≤ slice)
    (seen : increment (renew p a minimum slice worker) z = some k) :
    duties p a s worker z minimum slice ↔
      (83 ≤ minimum ∨ (79 ≤ minimum ∧ 14 ≤ slice) ∨ 15 ≤ slice) ∧
        plans (renew p a minimum slice worker) s z y v k := by
  rw [h.both ok size]
  apply and_congr_right
  intro paid
  have go := h.prepared.newAdmit ok minimum slice
  rw [if_pos (by omega)] at go
  have child : (renew p a minimum slice worker).dispatch z.child = .next z.service :=
    (h.prepared.workerStep (allowedUntil minimum slice z.child)).1
  exact and_congr Iff.rfl (twoTurns h.zero child
    (h.prepared.newReply (slice := slice) (by omega) minimum) go seen rfl)


#print axioms twoTurns
#print axioms Denied.allTurns
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
