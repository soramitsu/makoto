import HostGrantedOracle

/-! The real constructor dispatch and projected allocation must
    agree on the scope of their oracle reads. Test every live
    task, including workers not selected by the parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192
open Raw.Full.SharedHeap.Schedule

variable {p : Schema.Program} {budget : Raw.Budget} {rest : Mutex.Machine}
    {x y : Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault}
    {a r : Denial.Pool} {q : Mutex.Start} {n : Nat} {ids : List Nat}
    {s t : SharedHeap.State} {other : Sweep.Policy Mutex.Start Raw.Full.Value}
    {o : Heap.Oracle}


def answers : Answers Mutex.Start Raw.Full.Value Raw.Full.Fault :=
  {Tasks.Selection.Terminal.Search.closed with compare := some inferInstance}

theorem exactAnswers (m : Mutex.Machine) : Exact m answers :=
  ⟨by intros; contradiction,by intros; contradiction⟩

def localRead (p : Schema.Program) (budget : Raw.Budget) (q : Mutex.Start) :=
  decide (q.data.next < 2) || (wrapper p budget q).isNone

theorem dispatch (both : Both o) (ok : localRead p budget q = true) :
    (machine p budget o rest).dispatch q = (machine p budget grant rest).dispatch q := by
  simp only [localRead,Bool.or_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  rcases ok with below | absent
  · simp only [machine,driver,Constructor.fallback,Constructor.result,published,
      granted both below]
  simp only [machine,driver,Constructor.fallback,absent]

def live (p : Schema.Program) (budget : Raw.Budget) (r : Denial.Pool) (i : Nat) : Bool :=
  match r.tasks.read i with
  | some (.live _ q) => localRead p budget q
  | _ => true

theorem same (p : Schema.Program) (budget : Raw.Budget) (rest : Mutex.Machine)
    (i tag : Nat) (a : Denial.Pool) (q : Mutex.Start) (op : Mutex.Act) (o : Heap.Oracle) :
    alternatives (machine p budget o rest) answers a i tag q op =
      alternatives (machine p budget grant rest) answers a i tag q op := by
  cases op <;> rfl

theorem unchanged (both : Both o) (ok : ids.all (live p budget r) = true) :
    turns (machine p budget o rest) answers r ids =
      turns (machine p budget grant rest) answers r ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    rw [turns,turns,ih later]
    cases h : r.tasks.read i with
    | none => rfl
    | some j =>
      cases j with
      | done => rfl
      | live tag q =>
        simp only [live,h] at now
        simp only [dispatch both now,same p budget rest i tag r q _ o]

#print axioms exactAnswers
#print axioms dispatch
#print axioms same
#print axioms unchanged
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
