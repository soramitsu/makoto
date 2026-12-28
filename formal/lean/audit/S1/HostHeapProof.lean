import HostHeapStep

/-! At each step quantify over both allocation outcomes and one host
    choice. The pasting argument preserves all decisions before the
    allocation cursor. If the step leaves that cursor alone, the
    continuation can still use either next decision. -/
namespace Makoto.S1.HostReserve.VC
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind}
  {b : Raw.Budget} {n : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}

variable {s : State} {o u : Oracle} {rs : Machine.Tape obs} {d : X Change}
  {Q : Goal C} {limit : Bool}

theorem splitResult (act : Action obs) (o : Oracle) (rs : Machine.Tape obs) :
    ∃ tail, act o rs = fill tail (strip (act o rs)) := by
  cases act o rs with
  | error => exact ⟨rs,rfl⟩
  | ok a => exact ⟨a.data.host.tape,rfl⟩

theorem advances :
    s.next ≤ nextAt s (strip (operation cur p f s c.live.stack o rs)) := by
  cases h : operation cur p f s c.live.stack o rs with
  | error => exact Nat.le_succ _
  | ok v =>
    unfold operation at h
    exact (HostReserve.effectFlow h).1

theorem equivalent (prev : Oracle) :
    generate cur p f obs b limit Q n c s ↔ all cur p f obs b limit Q n prev c s := by
  induction n generalizing prev c s with
  | zero =>
    obtain ⟨rs⟩ := Machine.possible obs
    exact ⟨fun h _ _ _ => ⟨rfl,h⟩,fun h => (h prev (fun _ _ => rfl) rs).2⟩
  | succ n ih =>
    rw [generate,step]
    cases room : spent cur b c with
    | true =>
      obtain ⟨rs⟩ := Machine.possible obs
      simp only [ite_true]
      have used (o : Oracle) (rs : Machine.Tape obs) :
          fixed cur p f b limit Q (n+1) o rs c s ↔ limit = true := by
        rw [fixed,drive]
        simp [room,accept,engine,HostBox.engine]
      exact ⟨fun h o _ t => (used o t).mpr h,
        fun h => (used prev rs).mp (h prev (fun _ _ => rfl) rs)⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      let act := operation (obs := obs) cur p f s c.live.stack
      have here : Local s act := localStep s c.live.stack
      have later (o : Oracle) :
          generate cur p f obs b limit Q n = all cur p f obs b limit Q n o := by
        funext z t
        exact propext (ih (c := z) (s := t) o)
      constructor
      · intro ok o _ rs
        specialize ok (o s.next) (rs 0)
        obtain ⟨tail,ran⟩ := splitResult act o rs
        apply (single room ran).mpr
        rw [(here o rs).1,later o] at ok
        exact (combine (s := s)).mpr ok o (fun _ _ => rfl) tail
      · intro ok bit x
        let v : Oracle := fun i => if i = s.next then bit else prev i
        rw [later v]
        apply (combine (s := s)).mp
        intro u hist tail
        have ge : s.next ≤ nextAt s (select act bit x) :=
          advances (o := fun _ => bit) (rs := fun _ => x)
        have old : agree prev u s.next := by
          intro i lt
          exact (hist i (Nat.lt_of_lt_of_le lt ge)).trans (if_neg (Nat.ne_of_lt lt))
        have paste := (here (fun _ => bit) (fun _ => x)).2
        obtain ⟨t,ran⟩ := paste u tail (fun lt => (hist s.next lt).trans (if_pos rfl))
        exact (single room ran).mp (ok u old t)

theorem every :
    generate cur p f obs b limit Q n c s ↔
      ∀ o, ∀ rs : Machine.Tape obs, fixed cur p f b limit Q n o rs c s :=
  ⟨fun ok o => (equivalent o).mp ok o (fun _ _ => rfl),
    fun ok => (equivalent (fun _ => false)).mpr (fun o _ => ok o)⟩

#print axioms equivalent
#print axioms every
end Makoto.S1.HostReserve.VC
