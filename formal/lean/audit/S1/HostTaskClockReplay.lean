import HostTaskClockBound
import HostCellEntryMeter

/-! Replay an entire checked accept path against the parent's actual
    clock. Every host effect and ordinary step is selected again.
    Zero-cost transitions at the deadline are permitted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {b budget : Raw.Budget} {u : Mutex.Start} {f : Func} {xs : List Nat}

theorem replayAt (ran : runPathAt b p f xs q = some u)
    (depth : budget.depth = b.depth) (start : q.ctrl.ticks ≤ budget.steps) :
    q.ctrl.ticks ≤ u.ctrl.ticks ∧ runPathAt budget p f xs q =
      if u.ctrl.ticks ≤ budget.steps then some u else none := by
  induction xs generalizing q budget with
  | nil =>
    rw [runPathAt] at ran
    cases ran
    exact ⟨Nat.le_refl _,by rw [runPathAt,if_pos start]⟩
  | cons i xs ih =>
    rw [runPathAt] at ran ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ran
    obtain ⟨_,⟨⟨position,plain⟩,room⟩,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.isNone_iff_eq_none] at ran
    obtain ⟨_,⟨⟨shape,go⟩,no⟩,_,⟨⟨clear,cursor⟩,stock⟩,next⟩ := ran
    have later := Sequence.later (p := p) (b := b) (c := q.ctrl) d.advice
    have pay := metered start (show (Raw.step Raw.machine p b d.advice q.ctrl).status ≠
      .switched by rw [go];decide)
    have onward := (ih next (budget := { b with steps :=
      (Raw.step Raw.machine p b d.advice q.ctrl).state.ticks }) rfl (Nat.le_refl _)).1
    have mono := Nat.le_trans later onward
    refine ⟨mono,?_⟩
    cases free : spent Raw.machine budget q.ctrl with
    | false =>
      have same := samePaid (p := p) room free depth d.advice
      simp only [position,plain,beq_self_eq_true,Bool.not_false,Bool.and_self,
        guard,ite_true,pure_bind,same,shape,go,no,Option.isNone_none,clear,cursor,stock]
      exact (ih next depth (pay.mp free)).2
    | true =>
      have late := mt pay.mpr (by simp [free])
      have over : ¬u.ctrl.ticks ≤ budget.steps := fun fit => late (Nat.le_trans onward fit)
      simp [guard,over]

private theorem independentAt {k : Raw.Spine Raw.Window} {s : HostBox.Memory emptyObs}
    (ind : Mutex.independent p k = true) (o : Heap.Oracle) :
    effectAt Raw.machine (Mutex.generic o) p f s k =
      effectAt Raw.machine (Mutex.generic grant) p f s k := by
  cases k with
  | nil => rfl
  | cons a tail =>
    cases a with
    | loop l ph first => cases ph <;> rfl
    | block w =>
      simp only [Mutex.independent,effectAt] at ind ⊢
      cases read : Raw.machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,rest⟩ := pair
        rw [read] at ind
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at ind
        simp only [Mutex.generic,HostReserve.engine,HostReserve.perform,ind.1,
          Bool.false_eq_true,ite_false,HostBox.perform,ind.2]

theorem complete (ran : runPathAt b p f xs q = some u) (o : Heap.Oracle) :
    Live Raw.machine (Mutex.generic o) p f b xs.length q.ctrl q.data u.ctrl u.data ∧
      u.aux = q.aux ∧ u.data.next = q.data.next ∧ u.data.stock = q.data.stock ∧
      (xs ≠ [] → Passage p b q.ctrl u.ctrl) := by
  induction xs generalizing q with
  | nil =>
    rw [runPathAt] at ran
    cases ran
    exact ⟨.here _ _,rfl,rfl,rfl,by simp⟩
  | cons i xs ih =>
    rw [runPathAt] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ran
    obtain ⟨_,⟨⟨_,plain⟩,_⟩,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.isNone_iff_eq_none] at ran
    obtain ⟨_,⟨⟨shape,go⟩,no⟩,_,⟨⟨_,cursor⟩,stock⟩,next⟩ := ran
    obtain ⟨path,aux,last,held,more⟩ := ih next
    have same := independentAt (s := q.data) (f := f) plain o
    refine ⟨.more ⟨same.trans did,shape,go,no⟩ path,aux,last.trans cursor,held.trans stock,?_⟩
    intro _
    have step : Passage p b q.ctrl (Raw.step Raw.machine p b d.advice q.ctrl).state :=
      .one (by rw [go];rfl)
    by_cases done : xs = []
    · subst xs
      rw [runPathAt] at next
      cases next
      exact step
    exact .join step (more done)

#print axioms replayAt
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
