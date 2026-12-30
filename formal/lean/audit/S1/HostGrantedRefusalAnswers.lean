import HostGrantedBirthEnd

/-! For a finite refusal, the caller and projected allocations must use
    the same answers. No later oracle read can affect a checked step. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {rest : Mutex.Machine}
    {u v : Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault}
    {a r : Denial.Pool} {q : Mutex.Start} {n : Nat} {ids : List Nat}
    {s t : SharedHeap.State} {o z : Heap.Oracle} {cs : List Sweep.Change}

def Same (o z : Heap.Oracle) := ∀ i, i < 2 → o i = z i

theorem dispatch (bits : Same o z) (ok : localRead p b q = true) :
    (machine p b o rest).dispatch q = (machine p b z rest).dispatch q := by
  simp only [localRead,Bool.or_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
  rcases ok with below | absent
  · simp only [machine,driver,Constructor.fallback,Constructor.result,published,
      bits _ below]
  simp only [machine,driver,Constructor.fallback,absent]

theorem turnsAt (bits : Same o z) (ok : ids.all (live p b r) = true) :
    turns (machine p b o rest) answers r ids =
      turns (machine p b z rest) answers r ids := by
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
        simp only [dispatch bits now,Grant.same p b rest i tag r q _ o,Grant.same p b rest i tag r q _ z]

theorem adjust (bits : Same o z) {c : Sweep.Change} (ok : Grant.covered s c = true) :
    Sweep.adjust o s c = Sweep.adjust z s c := by
  cases c with
  | allocate i v =>
    have eq := bits _ (of_decide_eq_true ok)
    simp only [Sweep.adjust,SharedHeap.allocate,Heap.run,eq]
  | clone => simp only [Sweep.adjust,SharedHeap.alias,Heap.run]
  | _ => rfl

def allocate (z : Heap.Oracle) :
    SharedHeap.State → List Sweep.Change → Option SharedHeap.State
  | s,[] => some s
  | s,c::cs => do
    guard (Grant.covered s c)
    let v ← Sweep.adjust z s c
    allocate z v cs

theorem allocated (bits : Same o z) (ran : allocate z s cs = some t) :
    Sweep.applyAll o s cs = some t := by
  induction cs generalizing s with
  | nil => exact ran
  | cons c cs ih =>
    simp only [allocate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ran
    obtain ⟨_,ok,_,hit,next⟩ := ran
    rw [Sweep.applyAll,adjust bits ok,hit]
    exact ih next

#print axioms dispatch
#print axioms turnsAt
#print axioms adjust
#print axioms allocated
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
