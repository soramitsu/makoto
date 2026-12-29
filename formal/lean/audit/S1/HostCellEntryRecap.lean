import HostCellEntryShort

/-! Separate the caller's evaluator fuel from the program step budget.
    The stock follows evaluator fuel. At fixed depth, varying the step
    budget alone has no effect on argument preparation or fresh names. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

def recap (a : HostBox.Request obs) (m : Nat) :=
  {a with budget := {a.budget with steps := m}}

def Limited (p : Schema.Program) (a : HostBox.Request obs) :=
  Transcript.Cut (enter p a) (HostReserve.enter p a)

theorem limitOnly {j ticks : Nat}
    (err : HostReserve.enter p a = .rejected .limit j ticks) : Limited p a := by
  refine ⟨?_,j,ticks,err⟩
  cases eq : enter p a with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,h⟩ := open_iff.mp eq
    rw [h.issued.2.2] at err
    cases err

theorem lower (ready : Boot p a f c t) (le : m ≤ a.budget.steps)
    (h : Limited p a) : Limited p (recap a m) := by
  obtain ⟨depth,fn,start,frame⟩ := ready
  obtain ⟨_,j,ticks,err⟩ := h
  simp only [HostReserve.enter,Nat.ne_of_gt depth,ite_false,fn,start,frame] at err
  have test := StepBudget.compare (cur := Raw.machine) (eng := engine obs a.oracle)
    (p := p) (f := f) (small := (recap a m).budget) (b := a.budget)
    (s := HostBox.start a f t) (c := c) (n := a.fuel) le rfl
  rcases test with same|⟨i,clock,cut⟩
  · apply limitOnly (j := j) (ticks := ticks)
    simp only [HostReserve.enter,recap,Nat.ne_of_gt depth,ite_false,fn,start,frame]
    exact same.trans err
  · apply limitOnly (j := i) (ticks := clock)
    simp only [HostReserve.enter,recap,Nat.ne_of_gt depth,ite_false,fn,start,frame]
    exact cut

theorem lateClock (h : Opening p a q f c t) (low : m ≤ q.ctrl.ticks) :
    Limited p (recap a m) := by
  obtain ⟨last,_,_,path⟩ := h.arrived
  have bad := clockWindow (u := (recap a m).budget) (n := a.fuel) last path rfl
  rw [if_neg (fun both => Nat.not_lt_of_ge low both.2)] at bad
  simp only [Limited,HostReserve.enter,enter,recap,h.depth,Nat.ne_of_gt h.depth,ite_false,
    h.function,h.initial,h.prepared,decide_true,guard,ite_true,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some]
  exact bad

theorem recapped (h : Opening p a q f c t) (room : q.ctrl.ticks < m) :
    Opening p (recap a m) q f c t := by
  obtain ⟨last,k,lt,path⟩ := h.arrived
  exact ⟨h.depth,h.function,h.initial,h.prepared,sameHit last room rfl,
    k,lt,samePrefix path last.time room rfl⟩

#print axioms lower
#print axioms lateClock
#print axioms recapped

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
