import HostCellContinuousRound

/-! Each accepted turn has one scheduler result for the selected
    task. The two shared actions read the current cell at firing
    time. No statement proof is required of the search for a length. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

namespace Rounds

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {a u : Table} {n : Nat}

inductive Event (p : Schema.Program) (b : Raw.Budget) (a : Table) (w : Start) (u : Table) : Prop where
  | record {n d} (proof : Applied p b n a u 2 14 w d)
  | increment {n d x} (lookup : counter p b n w = some d)
      (prior : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
      (valid : Raw.Data.inRange .U64 x = true)
      (after : u = EchoCounter.after a 2 14 2 3 .service d.k x)
      (cell : u.cells.read 2 = some ⟨.atomic,3,EchoCounter.word ((x+1) % (2:Int)^64)⟩)
      (thread : u.tasks.read 2 = some (.live 14 (d.k 35 (EchoCounter.word x))))
  | returned {z} (ran : endAt p b w = some z)
      (done : u = {a with tasks := a.tasks.put 2 (some (.done 14 Raw.Full.unit))})

structure Turn (p : Schema.Program) (b : Raw.Budget) (a u : Table) : Prop where
  event : ∃ w, a.tasks.read 2 = some (.live 14 w) ∧ Event p b a w u
  actual : ∀ out, Choices.Chosen (model p b) a 2 out ↔ out = .running u
  other : ∀ j, j ≠ 2 → u.tasks.read j = a.tasks.read j

theorem selected {m : Mutex.Machine} {act : Act} {out : Choices.State}
    (live : a.tasks.read 2 = some (.live 14 w)) (eq : m.dispatch w = act) :
    Choices.Chosen m a 2 out ↔ Tasks.Fire m a 2 14 act out := by
  constructor
  · rintro ⟨_,_,h,ran⟩
    cases Option.some.inj (h.symm.trans live)
    rw [← eq]
    exact ran
  · intro ran
    exact ⟨14,w,live,eq.symm ▸ ran⟩

theorem turn (ok : next p b a = some u) : Turn p b a u := by
  simp only [next,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,live,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨plan,whereAt,ok⟩ := ok
  cases plan with
  | lock n =>
    have written : applyAt p b n a 2 = some u := ok
    obtain ⟨t,q,d,proof⟩ := applied written
    cases Option.some.inj (proof.live.symm.trans live)
    refine ⟨⟨w,live,.record proof⟩,?_,proof.tasks⟩
    have act : (model p b).dispatch w = dispatch p b n w := by simp [model,action,whereAt]
    obtain ⟨_,_,_,_,_,old,_,_,update,_⟩ := proof.recorded
    have oldPath := (proof.unique _).mpr rfl
    obtain ⟨t,q,h,fire⟩ := oldPath
    cases Option.some.inj (h.symm.trans live)
    have same := (Continuous.unique update proof.checked old _).mp fire
    cases same
    intro out
    rw [selected live act]
    exact Continuous.unique update proof.checked old _
  | add n =>
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨d,lookup,_,old,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i x
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,valid,rfl⟩ := ok
    have prior := Tasks.Selection.readCell_iff.mp old
    refine ⟨⟨w,live,.increment lookup prior valid rfl ?_ EchoCounter.continued⟩,?_,?_⟩
    · simpa [EchoCounter.update,EchoCounter.increments,Raw.Full.wrap] using
        (EchoCounter.contents (r := a) (i := 2) (tag := 14) (j := 2) (cell := 3)
          (a := .service) (k := d.k) (x := x))
    · intro out
      have act : (model p b).dispatch w = .atomic 2 3 (EchoCounter.op .service d.k) := by
        simp [model,action,whereAt,lookup]
      rw [selected live act]
      exact EchoCounter.transition (m := model p b) rfl prior
    · intro j ne
      simp [EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]
  | retire =>
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,finish,rfl⟩ := ok
    refine ⟨⟨w,live,.returned finish rfl⟩,?_,?_⟩
    · intro out
      have act : (model p b).dispatch w = .ret Raw.Full.unit := by
        simp [model,action,whereAt,finish]
      rw [selected live act]
      constructor
      · intro fire
        cases fire with
        | exit main => contradiction
        | finish _ => rfl
      · rintro rfl
        exact .finish (by decide)
    · intro j ne; simp [Tasks.Table.put,ne]

#print axioms turn
end Rounds

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
