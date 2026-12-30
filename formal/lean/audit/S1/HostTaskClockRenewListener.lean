import HostTaskClockRenewEntry

/-! Use a single service for every entry allowance. The scan still
    runs on the supplied clock. The payload, stack and counter
    survive seven forced selections. Only explicit faults remain
    on this listener, and all other packet duties stay in force. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup (After JobSafe shift)
open Transcript.Startup.Guard (launch atLaunch noReports)
variable {a : HostBox.Request emptyObs} {s : Setup} {worker : Raw.Budget}
    {drivers : Drivers} {minimum slice : Nat}

def Clear (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Setup) (minimum slice : Nat) (worker : Raw.Budget) :=
  ∀ why, ¬ Rounds.Reported (renew p a minimum slice worker) (launch s) why

theorem Ready.only [Meaning] (h : Ready bs p a s)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = [])
    (start : 57 ≤ minimum) (pos : 0 < slice) (n : Nat) :
    Coverage.Result p (recap a n) f (renew p a minimum slice worker) true
        (Dispatch.read bs (recap a n)) ↔ (28 < n → Clear p a s minimum slice worker) := by
  by_cases room : 28 < n
  · rw [h.fromHandoff room slot out]
    dsimp only
    rw [activeEntry pos]
    let m := renew p a minimum slice worker
    have go := shift (good := JobSafe m) (h.renewed start slice worker)
      (fun r z step => ⟨by simp,fun _ same => by cases same;exact ⟨z,step⟩⟩)
    obtain ⟨joint,slots⟩ := atLaunch h valid
    have right := noReports (renewRules p a minimum slice worker) joint slots
    exact (go.trans right).trans ⟨fun clear _ => clear,fun prove => prove room⟩
  · obtain ⟨j,ticks,stop⟩ := h.early (Nat.le_of_not_lt room)
    rw [stop]
    exact ⟨fun _ late => False.elim (room late),fun _ => ⟨rfl,rfl⟩⟩

theorem Ready.uniform [Meaning] (h : Ready bs p a s)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = [])
    (start : 57 ≤ minimum) (pos : 0 < slice) :
    (∀ n, Coverage.Result p (recap a n) f (renew p a minimum slice worker) true
        (Dispatch.read bs (recap a n))) ↔ Clear p a s minimum slice worker := by
  constructor
  · intro all
    exact (h.only valid slot out start pos 29).mp (all 29) (by decide)
  · intro clean n
    exact (h.only valid slot out start pos n).mpr (fun _ => clean)


#print axioms Ready.only
#print axioms Ready.uniform
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
