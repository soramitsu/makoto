import HostMixedCapacitySafe
import HostMixedListenMinimum

/-! The actual time spent by both readers and empty_stats
    covers the service threshold. With seven renewal ticks,
    remove the positive setup, all retried reads and each
    checked launch from the two-grant scheduler obligation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Response
open Listener.Configured (time received)
variable {v w c : Mutex.Start} {flag : Bool} {status : Int} {d : Mutex.Machine}
    {s : Mutex.Table} {i : Nat}

variable {service : HostBox.Request emptyObs}

theorem readyRead (target : Target a) (miss : openAt p level a = none)
    (late : 38 ≤ a.ctrl.ticks) (only : Only t a) :
    let d := control p level minimum slice worker b o m
    following p level minimum slice m d t a ↔ Ends p level minimum slice worker m d t a := by
  intro d
  have waiting : Waiting p level a := ⟨target.current,target.ordinary,miss,late⟩
  refine Iff.trans ?_ (endpoints waiting only)
  refine firstRead.symm.trans ?_
  rw [only.enabled]
  unfold d control
  rw [readTurn target miss]

def required (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine)
    (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) (cap : Nat) : Prop :=
  let d := control p level minimum slice worker req.budget req.oracle m
  let t := launch v j body
  let a := parentAt v j body
  Both.allows req service v.ctrl.ticks 1 0 = true →
    Both.allows req service v.ctrl.ticks 6 1 = true →
      if cap = 0 then Ends p level minimum slice worker m d t a else
      match Raw.Retry.listener body with
      | none => False
      | some l =>
        let u := headerAt a body l a.ctrl.ticks cap
        Ends p level minimum slice worker m d (t.resume 1 10 u) u

theorem reduces (h : Context p req r x q addr cap) (ok : Capacity.ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (lower : Minimum.checked p = true) (wide : 7 ≤ slice) :
    let v := node req r x q addr y
    Capacity.required p req service level minimum slice worker m v j (code r x q) cap ↔
      required p req service level minimum slice worker m v j (code r x q) cap := by
  intro v
  let body := code r x q
  let a := parentAt v j body
  obtain ⟨l,loop,_,_,seen⟩ := enterAt h ok listener filled mk level
  have one : Only (launch v j body) a := alone _
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks+10
    have paid := Minimum.bound h lower filled
    omega
  have paid : a.ctrl.ticks+7 ≤ Listener.allowance minimum slice a :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  unfold Capacity.required required
  rw [loop]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  change remaining p level minimum slice m _ (launch v j body) a _ cap ↔ _
  unfold remaining
  by_cases off : cap = 0
  · have miss : openAt p level a = none := seen.first.trans (if_neg (fun h => h.2 off))
    rw [if_neg (fun h => h.2 off),if_pos off]
    exact readyRead seen.test miss late one
  rw [if_pos ⟨late,off⟩,if_neg off,and_iff_right paid]
  have after : 38 ≤ (headerAt a body l a.ctrl.ticks cap).ctrl.ticks := by
    change 38 ≤ a.ctrl.ticks + cost cap + 3
    omega
  exact readyRead seen.header seen.next after (one.resume _)

def tasks (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine) : Prop :=
  ∀ r, Ran p req r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + Decision.cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps →
        ∀ j, make p req.budget (node req r x q addr y) = some j →
          required p req service level minimum slice worker m
            (node req r x q addr y) j (code r x q) cap

theorem tasksIff (ok : Capacity.ready p = true) (lower : Minimum.checked p = true)
    (wide : 7 ≤ slice) :
    Both.tasks p req service (install p level minimum slice worker m) ↔
      tasks p req service level minimum slice worker m := by
  refine (Capacity.tasksIff ok).trans ?_
  constructor
  · intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
    exact (reduces (level := level) (worker := worker) (minimum := minimum)
      h ok pos fill mk lower wide).mp (safe r ran x parsed q addr cap h pos y fill fuel time j mk)
  intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
  exact (reduces h ok pos fill mk lower wide).mpr (safe r ran x parsed q addr cap h pos y fill fuel time j mk)

#print axioms readyRead
#print axioms reduces
#print axioms tasksIff
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
