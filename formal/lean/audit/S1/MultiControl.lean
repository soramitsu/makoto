import MultiSites

/-! Execution of the enclosing control flow. A loop cut retains both
roots and the decremented cursor. A recursive call transfers both updated
roots to a fresh frame, then writes both results back. -/
namespace Makoto.S1.Multi

variable {q : Shape} {s : Frame} {a : Roots} {x : Int} {i k limit : Nat}

theorem Shape.guarded_ok (bounded : q.Bounded) (safe : q.Safe) (base : State q.n q.m s a)
    (idx : s 2 = some (.num .usize i)) (arg : s 3 = some (.num .u8 x))
    (caps : limit ≤ q.n ∧ limit ≤ q.m) :
    Complete q 5 s i (fun _ => q.code.guarded limit s)
      (if i < limit then q.code.effect i x a else a) := by
  let t := setSlot s 4 (some (.scalar (.flag (decide (i < limit)))))
  have frame : Stable 4 (5 + q.code.temps) s t := Stable.slot _ _ (by decide) (by omega)
  have fit : limit < 2^64 := by have sz := bounded.1; omega
  have test : q.code.guarded limit s = if i < limit then q.code.run 2 2 5 t else some t := by
    simp [Code.guarded,Dynamic.cmp_lt ⟨6,0⟩ idx fit,choose,Except.toOption,t]
  have state : State q.n q.m t a := base.slot _ (by decide)
  by_cases taken : i < limit
  · obtain ⟨out,run,arr,keep⟩ := Code.run_ok (src := 2) (site := 2) (dst := 5)
      bounded.2.2.2 safe.2.2.1 state idx arg (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega)
    rw [if_pos taken] at test ⊢
    exact ⟨out,fun _ _ => test.trans run,arr,frame.trans (keep.widen (by decide) (Nat.le_refl _))⟩
  · rw [if_neg taken] at test ⊢
    exact ⟨t,fun _ _ => test,state,frame⟩

theorem Shape.rounds_ok (bounded : q.Bounded) (safe : q.Safe) (base : State q.n q.m s a)
    (idx : s 4 = some (.num .usize k)) (arg : s 3 = some (.num .u8 x))
    (kp : k ≤ q.n) (kq : k ≤ q.m) :
    Complete q 7 s k (fun fuel => q.code.rounds 1 fuel s) (q.code.sweep x k a) := by
  induction k generalizing s a with
  | zero =>
    let t := setSlot s 5 (some (.scalar (.flag false)))
    refine ⟨t,?_,base.slot _ (by decide),Stable.slot _ _ (by decide) (by omega)⟩
    rintro (_|f) enough
    · omega
    · simp [Code.rounds,Dynamic.cmp_gt ⟨6,2⟩ idx,choose,Except.toOption,t]
  | succ k ih =>
    let t := setSlot s 5 (some (.scalar (.flag true)))
    let u := setSlot t 6 (some (.num .usize k))
    let v := setSlot u 4 (some (.num .usize k))
    have st : Stable 4 (7 + q.code.temps) s t := Stable.slot _ _ (by decide) (by omega)
    have tu : Stable 4 (7 + q.code.temps) t u := Stable.slot _ _ (by decide) (by omega)
    have uv : Stable 4 (7 + q.code.temps) u v := Stable.slot _ _ (by decide) (by omega)
    have small : k < 2^64 := by have sz := bounded.1; omega
    have sub := Dynamic.decrement (src := 4) (dst := 6) (s := t) ⟨6,3⟩ idx small
    have set := Dynamic.update_copy (src := 6) (dst := 4) (s := u) (k := k) ⟨6,4⟩ (if_pos rfl)
    have state : State q.n q.m v a := ⟨base.p,base.q,base.left,base.right⟩
    obtain ⟨w,run,arr,keep⟩ := Code.run_ok (src := 4) (site := 5) (dst := 7) (k := k)
      bounded.2.2.2 safe.2.2.1 state (if_pos rfl) arg (by decide) (by decide) (by decide)
      small kp kq
    have dec : w 4 = some (.num .usize k) := (keep 4 (by decide) (Or.inl (by decide))).trans
      (if_pos rfl)
    obtain ⟨out,tail,root,frame⟩ := ih arr dec
      ((keep 3 (by decide) (Or.inl (by decide))).trans arg) (by omega) (by omega)
    have vw : Stable 4 (7 + q.code.temps) v w := keep.widen (by decide) (Nat.le_refl _)
    refine ⟨out,?_,root,st.trans (tu.trans (uv.trans (vw.trans frame)))⟩
    rintro (_|f) enough
    · omega
    · simp only [Code.rounds,Dynamic.cmp_gt ⟨6,2⟩ idx]
      change (do
        let a ← (execute ⟨6,3⟩ t (.bind 6 (.binary .sub (.copy 4) (.const (.num .usize 1))))).toOption
        let b ← (execute ⟨6,4⟩ a (.assign ⟨4,[]⟩ (.copy 6))).toOption
        q.code.rounds 1 f (← q.code.run 4 5 7 b)) = _
      rw [sub]
      change (do
        let b ← (execute ⟨6,4⟩ u (.assign ⟨4,[]⟩ (.copy 6))).toOption
        q.code.rounds 1 f (← q.code.run 4 5 7 b)) = _
      rw [set]
      change (q.code.run 4 5 7 v >>= q.code.rounds 1 f) = _
      rw [run]
      exact tail f (by omega)

theorem Shape.descent_ok (bounded : q.Bounded) (safe : q.Safe) (base : State q.n q.m s a)
    (idx : s 2 = some (.num .usize k)) (arg : s 3 = some (.num .u8 x))
    (kp : k ≤ q.n) (kq : k ≤ q.m) :
    Complete q 6 s k (fun fuel => q.code.descent 1 fuel s) (q.code.sweep x k a) := by
  induction k generalizing s a with
  | zero =>
    let t := setSlot s 4 (some (.scalar (.flag false)))
    refine ⟨t,?_,base.slot _ (by decide),Stable.slot _ _ (by decide) (by omega)⟩
    rintro (_|f) enough
    · omega
    · simp [Code.descent,Dynamic.cmp_gt ⟨6,0⟩ idx,choose,Except.toOption,t]
  | succ k ih =>
    let t := setSlot s 4 (some (.scalar (.flag true)))
    let u := setSlot t 5 (some (.num .usize k))
    have st : Stable 4 (6 + q.code.temps) s t := Stable.slot _ _ (by decide) (by omega)
    have tu : Stable 4 (6 + q.code.temps) t u := Stable.slot _ _ (by decide) (by omega)
    have small : k < 2^64 := by have sz := bounded.1; omega
    have sub := Dynamic.decrement (src := 2) (dst := 5) (s := t) ⟨6,2⟩ idx small
    have state : State q.n q.m u a := ⟨base.p,base.q,base.left,base.right⟩
    obtain ⟨v,run,arr,keep⟩ := Code.run_ok (src := 5) (site := 3) (dst := 6) (k := k)
      bounded.2.2.2 safe.2.2.1 state (if_pos rfl) arg (by decide) (by decide) (by decide)
      small kp kq
    have dec : v 5 = some (.num .usize k) := (keep 5 (by decide) (Or.inl (by decide))).trans
      (if_pos rfl)
    let ws := q.code.effect k x a
    have pass := prepare_rec arr.p arr.q arr.left.live arr.right.live dec
      ((keep 3 (by decide) (Or.inl (by decide))).trans arg)
    have fresh : State q.n q.m (initial ws.1 ws.2 k x) ws := ⟨rfl,rfl,arr.left,arr.right⟩
    obtain ⟨out,tail,root,_⟩ := ih fresh rfl rfl (by omega) (by omega)
    let ys := q.code.sweep x k ws
    have finished := finish_rec v root.p root.q root.left.live root.right.live
    have uv : Stable 4 (6 + q.code.temps) u v := keep.widen (by decide) (Nat.le_refl _)
    have back : Stable 4 (6 + q.code.temps) v (restore v ys.1 ys.2) := by
      intro j pos _
      simp [restore,setSlot,show j ≠ 1 by omega,show j ≠ 0 by omega]
    refine ⟨restore v ys.1 ys.2,?_,⟨rfl,rfl,root.left,root.right⟩,st.trans (tu.trans (uv.trans back))⟩
    rintro (_|f) enough
    · omega
    · simp only [Code.descent,Dynamic.cmp_gt ⟨6,0⟩ idx]
      change (do
        let a ← (execute ⟨6,2⟩ t (.bind 5 (.binary .sub (.copy 2) (.const (.num .usize 1))))).toOption
        let b ← q.code.run 5 3 6 a
        let (saved,input) ← Mixed.prepare b recPlan
        let z ← q.code.descent 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [sub]
      change (do
        let b ← q.code.run 5 3 6 u
        let (saved,input) ← Mixed.prepare b recPlan
        let z ← q.code.descent 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [run]
      change (do
        let (saved,input) ← Mixed.prepare v recPlan
        let z ← q.code.descent 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [pass]
      change (q.code.descent 1 f (initial ws.1 ws.2 k x) >>= fun z => Mixed.finish recPlan v z .unit) = _
      have recursive : q.code.descent 1 f (initial ws.1 ws.2 k x) = some out := tail f (by omega)
      rw [recursive]
      exact finished

end Makoto.S1.Multi
