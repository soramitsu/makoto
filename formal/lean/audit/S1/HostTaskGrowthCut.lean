import HostTaskGrowthBudget

/-! A parent may move past the earlier limit only on a checked
    cycle transition. Reaching the real deadline needs no fabricated
    transition. Preserve both the cell store and every other task. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Coverage (replayed)
variable {yes allow : Bool} {q v u : Mutex.Start} {r t : Mutex.Table} {act : Mutex.Act}

theorem changed (hit : (fresh p).dispatch v = act) (diff : act ≠ (current p).dispatch v) :
    (current p).dispatch v = .fault .limit ∧ spent Raw.machine allowance v.ctrl = false ∧
    Cycle.Turn p allowance v act ∧ ∀ k : Mutex.Machine, OnReplies p allowance k v act := by
  simp only [fresh,current,machine,driver,fallback] at hit diff ⊢
  cases built : make p allowance v with
  | some => simp only [built] at hit diff; exact False.elim (diff hit.symm)
  | none =>
    cases wrap : wrapper p allowance v with
    | some => simp only [built,wrap] at hit diff; exact False.elim (diff hit.symm)
    | none =>
      simp only [built,wrap] at hit diff
      exact progress hit diff

def finish (p : Schema.Program) (v : Mutex.Start) : Option Mutex.Start :=
  if spent Raw.machine allowance v.ctrl then some v else
  match (fresh p).dispatch v with
  | .next u => some u
  | _ => none

structure Window (p : Schema.Program) (t : Mutex.Table) (v u : Mutex.Start) : Prop where
  final : ∃ last, Tasks.Reachable (fresh p) (.running t) (.running last) ∧
    last.tasks.read 1 = some (.live 10 u) ∧ last.cells = t.cells ∧
    (∀ i, i ≠ 1 → last.tasks.read i = t.tasks.read i)
  bounded : spent Raw.machine allowance u.ctrl = true ∧ u.ctrl.ticks = 88
  paid : (spent Raw.machine allowance v.ctrl = true ∧ u = v) ∨
    (spent Raw.machine allowance v.ctrl = false ∧ Cycle.Turn p allowance v (.next u) ∧
      Passage p allowance v.ctrl u.ctrl)

theorem window (old : (current p).dispatch v = .fault .limit)
    (live : t.tasks.read 1 = some (.live 10 v)) (run : finish p v = some u)
    (done : spent Raw.machine allowance u.ctrl = true) (tick : u.ctrl.ticks = 88) :
    Window p t v u := by
  unfold finish at run
  split at run
  · cases run
    exact ⟨⟨_,.refl,live,rfl,fun _ _ => rfl⟩,⟨done,tick⟩,.inl ⟨done,rfl⟩⟩
  split at run <;> try contradiction
  rename_i w ran
  cases run
  obtain ⟨_,unspent,checked,pass⟩ := changed ran (by rw [old]; simp)
  have fired : Tasks.Step (fresh p) (.running t) (.running (t.resume 1 10 u)) := by
    exact .schedule live (by rw [ran];exact .next)
  refine ⟨⟨_,.step .refl fired,?_,rfl,?_⟩,⟨done,tick⟩,.inr ⟨unspent,checked,pass (fresh p)⟩⟩
  · simp [Tasks.Pool.resume,Tasks.Table.put]
  · intro i ne
    simp [Tasks.Pool.resume,Tasks.Table.put,ne]


#print axioms changed
#print axioms window
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
