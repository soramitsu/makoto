import MultiRun

/-! Each call sees both roots at the preceding join. A skipped branch
contributes no effects but its reserved temporaries and sites count
towards the numbering of the continuation. -/
namespace Makoto.S1.Multi

variable {c : Code} {a : Roots} {s : Frame} {n m src site dst k : Nat} {x : Int}

theorem choose (site dst : Nat) (s : Frame) (b : Bool) :
    Dynamic.flagAt site (setSlot s dst (some (.scalar (.flag b)))) dst = .ok b :=
  Dynamic.flagAt_ok (if_pos rfl)

theorem Code.run_ok (bounded : c.bounded = true) (fits : c.fits n m = true)
    (initial : State n m s a) (idx : s src = some (.num .usize k))
    (arg : s 3 = some (.num .u8 x)) (lo : 3 < dst) (srcLo : 1 < src) (srcHi : src < dst)
    (small : k < 2^64) (kp : k < n) (kq : k < m) :
    ∃ t, c.run src site dst s = some t ∧ State n m t (c.effect k x a) ∧
      Stable dst (dst+c.temps) s t := by
  induction c generalizing site dst s a with
  | done => exact ⟨s,rfl,initial,fun _ _ _ => rfl⟩
  | call rev fixed more ih =>
    simp only [Code.bounded,Code.fits,Bool.and_eq_true,decide_eq_true_eq] at bounded fits
    have fit : fixed.getD k < if rev then m else n := by
      have ok := fits.1
      cases fixed with
      | none => cases rev <;> first | exact kp | exact kq
      | some z => exact of_decide_eq_true ok
    obtain ⟨t,ran,p,q,keep⟩ := step_ok (site := site) (rev := rev) (fixed := fixed)
      initial.left initial.right initial.p initial.q idx arg lo srcLo srcHi small bounded.1 kp kq fit
    have live := changed_cells (rev := rev) (fixed := fixed) (k := k) (x := x)
      initial.left initial.right
    have saved : State n m t (changed rev fixed k x a) := ⟨p,q,live.1,live.2⟩
    obtain ⟨u,tail,arrays,rest⟩ := ih (site := site+3) (dst := dst+2) bounded.2 fits.2 saved
      ((keep src srcLo (Or.inl srcHi)).trans idx) ((keep 3 (by decide) (Or.inl lo)).trans arg)
      (by omega) (by omega)
    refine ⟨u,by simp [run,ran,tail],arrays,?_⟩
    intro j pos off
    rw [temps] at off
    exact (rest j pos (by omega)).trans (keep j pos (by omega))
  | guard cap yes more ihYes ihMore =>
    simp only [Code.bounded,Code.fits,Bool.and_eq_true,decide_eq_true_eq] at bounded fits
    let t := setSlot s dst (some (.scalar (.flag (decide (k < cap)))))
    have test : (Code.guard cap yes more).run src site dst s = (do
        let u ← if k < cap then yes.run src (site+2) (dst+1) t else some t
        more.run src (site+2+yes.sites) (dst+1+yes.temps) u) := by
      simp [Code.run,Dynamic.cmp_lt ⟨6,site⟩ idx bounded.1.1.1.2,choose,Except.toOption,t]
    have st : State n m t a := initial.slot _ (by omega)
    have index : t src = some (.num .usize k) := (slot_frame _ _ (by omega)).trans idx
    have byte : t 3 = some (.num .u8 x) := (slot_frame _ _ (by omega)).trans arg
    have branch : ∃ u,
        (if k < cap then yes.run src (site+2) (dst+1) t else some t) = some u ∧
        State n m u (if k < cap then yes.effect k x a else a) ∧
        Stable (dst+1) (dst+1+yes.temps) t u := by
      by_cases active : k < cap
      · rw [if_pos active,if_pos active]
        exact ihYes bounded.1.2 fits.1 st index byte (by omega) (by omega)
      · rw [if_neg active,if_neg active]
        exact ⟨t,rfl,st,fun _ _ _ => rfl⟩
    obtain ⟨u,selected,mid,keep⟩ := branch
    obtain ⟨v,tail,arrays,rest⟩ := ihMore (site := site+2+yes.sites) (dst := dst+1+yes.temps)
      bounded.2 fits.2 mid ((keep src srcLo (by omega)).trans index)
      ((keep 3 (by decide) (by omega)).trans byte) (by omega) (by omega)
    refine ⟨v,?_,arrays,?_⟩
    · rw [test]
      by_cases active : k < cap
      · rw [if_pos active] at selected
        simp [active,selected,tail]
      · rw [if_neg active] at selected
        cases selected
        simp [active,tail]
    intro j pos off
    rw [temps] at off
    have frame : t j = s j := slot_frame _ _ (by omega)
    exact (rest j pos (by omega)).trans ((keep j pos (by omega)).trans frame)

end Makoto.S1.Multi
