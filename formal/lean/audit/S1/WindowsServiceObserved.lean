import HostCellEntryCombined

/-! Trace a failing operation through every prior ordinary step.
    The only discrepancy between the raw data driver and the combined
    driver is the first recognized constructor at the exact failing cut. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full HostLive HostLive.StaticFlow.CellStep.Constructor
open HostLive.StaticFlow.CellStep Entry
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c z : Raw.Config Raw.Window} {s v : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {why : Raw.Full.Fault} {out : Dispatch.Result obs}

def Seen (z : Raw.Config Raw.Window) (v : HostBox.Memory obs) (why : Raw.Full.Fault) :
    Dispatch.Result obs → Prop
  | .ordinary (.rejected e site ticks) =>
    why = e ∧ site = place Raw.machine z.live.stack ∧ ticks = z.ticks + 1
  | .ordinary (.success _) => False
  | .handoff w => why = .invalid ∧ w = ⟨z,v,fun _ => none⟩

theorem before {d : HostBox.Change obs} (seen : Seen z v why out) :
    Seen z v why (Dispatch.prior d out) := by
  cases out with
  | ordinary result => cases result <;> exact seen
  | handoff => exact seen

theorem failure (bad : Fails Raw.machine (Entry.engine obs o) p f b z v why) :
    Seen z v why (Dispatch.eval p f b o (n+1) z v) := by
  rw [Fails] at bad
  rw [Dispatch.eval]
  simp only
  split at bad
  · rename_i late
    rw [if_pos late]
    exact ⟨bad,rfl,rfl⟩
  rename_i early
  rw [if_neg early]
  cases h : effectAt Raw.machine (Entry.engine obs o) p f v z.live.stack with
  | error e =>
    rw [h] at bad
    cases e <;> try exact ⟨bad,rfl,rfl⟩
    unfold boundary
    simp only [Option.bind_eq_bind,Option.pure_def]
    cases make p b (⟨z,v,fun _ => none⟩ : Node obs)
    · exact ⟨bad,rfl,rfl⟩
    exact ⟨bad,rfl⟩
  | ok d =>
    rw [h] at bad
    dsimp only at bad ⊢
    split at bad
    · rename_i shape
      rw [if_pos shape]
      split at bad
      · contradiction
      · rename_i x returned val
        rw [returned,val]
        dsimp only
        rw [if_neg (Bool.eq_false_iff.mp bad.1)]
        exact ⟨bad.2,rfl,rfl⟩
      · rename_i miss
        split <;> first | exact ⟨bad,rfl,rfl⟩ | grind
    · rename_i shape
      rw [if_neg shape]
      exact ⟨bad,rfl,rfl⟩

theorem observed (path : Live Raw.machine (Entry.engine obs o) p f b k c s z v)
    (room : k < n) (bad : Fails Raw.machine (Entry.engine obs o) p f b z v why) :
    Seen z v why (Dispatch.eval p f b o n c s) := by
  induction path generalizing n with
  | here =>
    cases n with
    | zero => contradiction
    | succ n => exact failure bad
  | @more k c z s v d go tail ih =>
    cases n with
    | zero => omega
    | succ n =>
      have early := Raw.Full.unspent (.inl go.2.2.1)
      simp only [Dispatch.eval,early,Bool.false_eq_true,ite_false,go.1,go.2.1,
        ite_true,go.2.2.1,go.2.2.2]
      exact before (ih (by omega) bad)

theorem cost (path : Live Raw.machine (Entry.engine obs o) p f b k c s z v)
    (start : c.ticks ≤ b.steps) : z.ticks ≤ b.steps := by
  induction path with
  | here => exact start
  | more go _ ih =>
    exact ih ((metered start (by simp [go.2.2.1])).mp (Raw.Full.unspent (.inl go.2.2.1)))

#print axioms failure
#print axioms observed
#print axioms cost
end Makoto.S1.WindowsSource.EchoLaunch
