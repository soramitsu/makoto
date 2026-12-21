import ChainSites

/-! All sites share the current frame. A loop iteration reuses the now
empty ownership slots. A recursive descent takes the updated roots to a
fresh frame, then restores all three to the suspended caller. -/
namespace Makoto.S1.Chain

variable {q : Shape} {s : Frame} {a : Roots} {x : Int} {i k limit : Nat} {grants : Grants}

private theorem choose (site dst : Nat) (s : Frame) (b : Bool) :
    Dynamic.flagAt site (setSlot s dst (some (.scalar (.flag b)))) dst = .ok b :=
  Dynamic.flagAt_ok (if_pos rfl)

theorem Shape.guarded_ok (bounded : q.Bounded) (safe : q.Safe) (base : State q.sizes s a)
    (idx : s 3 = some (.num .usize i)) (arg : s 4 = some (.num .u8 x))
    (free : Vacant s 6 q.calls) (cap : limit = q.limit) :
    Complete q 6 s i (fun _ => guarded q.calls grants limit s)
      (if i < limit then effect grants i x q.calls 2 a else a) := by
  let t := setSlot s 5 (some (.scalar (.flag (decide (i < limit)))))
  have frame : Stable 5 (6 + 8 * q.calls.length) s t := Stable.slot _ _ (by decide) (by omega)
  have fit : limit < 2^64 := by have sz := Shape.limit_small bounded; omega
  have test : guarded q.calls grants limit s =
      if i < limit then atIndex q.calls grants 2 3 6 t else some t := by
    simp [guarded,guardBody,Dynamic.cmp_lt ⟨6,0⟩ idx fit,choose,Except.toOption,t]
  have state : State q.sizes t a := base.slot _ (by decide)
  have vacant : Vacant t 6 q.calls := free.slot _ (by decide)
  have localFlag : ScalarTemps s t := ScalarTemps.slot _ _ _
  by_cases taken : i < limit
  · obtain ⟨out,run,arr,keep,clear,temps⟩ := Shape.atIndex_ok (src := 3) (site := 2) (dst := 6)
      (grants := grants) bounded safe state idx arg (by decide) (by decide) (by decide)
      (by omega) vacant
    rw [if_pos taken] at test ⊢
    exact ⟨out,fun _ _ => test.trans run,arr,frame.trans (keep.widen (by decide) (Nat.le_refl _)),
      clear,localFlag.trans temps⟩
  · rw [if_neg taken] at test ⊢
    exact ⟨t,fun _ _ => test,state,frame,vacant,localFlag⟩

theorem Shape.rounds_ok (bounded : q.Bounded) (safe : q.Safe) (base : State q.sizes s a)
    (idx : s 5 = some (.num .usize k)) (arg : s 4 = some (.num .u8 x))
    (free : Vacant s 8 q.calls) (cap : k ≤ q.limit) :
    Complete q 8 s k (fun fuel => rounds q.calls grants 1 fuel s)
      (sweep q.calls grants 5 x k a) := by
  induction k generalizing s a with
  | zero =>
    let t := setSlot s 6 (some (.scalar (.flag false)))
    refine ⟨t,?_,base.slot _ (by decide),Stable.slot _ _ (by decide) (by omega),
      free.slot _ (by decide),ScalarTemps.slot _ _ _⟩
    rintro (_|f) enough
    · omega
    · simp [rounds,loopBody,Dynamic.cmp_gt ⟨6,2⟩ idx,choose,Except.toOption,t]
  | succ k ih =>
    let t := setSlot s 6 (some (.scalar (.flag true)))
    let u := setSlot t 7 (some (.num .usize k))
    let v := setSlot u 5 (some (.num .usize k))
    have st : Stable 5 (8 + 8 * q.calls.length) s t := Stable.slot _ _ (by decide) (by omega)
    have tu : Stable 5 (8 + 8 * q.calls.length) t u := Stable.slot _ _ (by decide) (by omega)
    have uv : Stable 5 (8 + 8 * q.calls.length) u v := Stable.slot _ _ (by decide) (by omega)
    have small : k < 2^64 := by have sz := Shape.limit_small bounded; omega
    have sub := Dynamic.decrement (src := 5) (dst := 7) (s := t) ⟨6,3⟩ idx small
    have set := Dynamic.update_copy (src := 7) (dst := 5) (s := u) (k := k) ⟨6,4⟩ (if_pos rfl)
    have state : State q.sizes v a :=
      ((base.slot _ (by decide)).slot _ (by decide)).slot _ (by decide)
    have vacant : Vacant v 8 q.calls :=
      ((free.slot _ (by decide)).slot _ (by decide)).slot _ (by decide)
    have sv : ScalarTemps s v := (ScalarTemps.slot s 6 (.flag true)).trans
      ((ScalarTemps.slot t 7 (.num .usize k)).trans (ScalarTemps.slot u 5 (.num .usize k)))
    obtain ⟨w,run,arr,keep,clear,temps⟩ := Shape.atIndex_ok (src := 5) (site := 5) (dst := 8) (k := k)
      (grants := grants) bounded safe state (if_pos rfl) arg (by decide) (by decide) (by decide)
      (by omega) vacant
    have dec : w 5 = some (.num .usize k) := (keep 5 (by decide) (.inl (by decide))).trans
      (if_pos rfl)
    obtain ⟨out,tail,root,frame,empty,rest⟩ := ih arr dec
      ((keep 4 (by decide) (.inl (by decide))).trans arg) clear (by omega)
    have vw : Stable 5 (8 + 8 * q.calls.length) v w := keep.widen (by decide) (Nat.le_refl _)
    refine ⟨out,?_,root,st.trans (tu.trans (uv.trans (vw.trans frame))),empty,
      sv.trans (temps.trans rest)⟩
    rintro (_|f) enough
    · omega
    · simp only [rounds,loopBody,Dynamic.cmp_gt ⟨6,2⟩ idx]
      change (do
        let a ← (execute ⟨6,3⟩ t (.bind 7 (.binary .sub (.copy 5) (.const (.num .usize 1))))).toOption
        let b ← (execute ⟨6,4⟩ a (.assign ⟨5,[]⟩ (.copy 7))).toOption
        rounds q.calls grants 1 f (← atIndex q.calls grants 5 5 8 b)) = _
      rw [sub]
      change (do
        let b ← (execute ⟨6,4⟩ u (.assign ⟨5,[]⟩ (.copy 7))).toOption
        rounds q.calls grants 1 f (← atIndex q.calls grants 5 5 8 b)) = _
      rw [set]
      change (atIndex q.calls grants 5 5 8 v >>= rounds q.calls grants 1 f) = _
      rw [run]
      exact tail f (by omega)

theorem Shape.descent_ok (bounded : q.Bounded) (safe : q.Safe) (base : State q.sizes s a)
    (idx : s 3 = some (.num .usize k)) (arg : s 4 = some (.num .u8 x))
    (free : Vacant s 7 q.calls) (cap : k ≤ q.limit) :
    Complete q 7 s k (fun fuel => descent q.calls grants 1 fuel s)
      (sweep q.calls grants 3 x k a) := by
  induction k generalizing s a with
  | zero =>
    let t := setSlot s 5 (some (.scalar (.flag false)))
    refine ⟨t,?_,base.slot _ (by decide),Stable.slot _ _ (by decide) (by omega),
      free.slot _ (by decide),ScalarTemps.slot _ _ _⟩
    rintro (_|f) enough
    · omega
    · simp [descent,recurse,Dynamic.cmp_gt ⟨6,0⟩ idx,choose,Except.toOption,t]
  | succ k ih =>
    let t := setSlot s 5 (some (.scalar (.flag true)))
    let u := setSlot t 6 (some (.num .usize k))
    have st : Stable 5 (7 + 8 * q.calls.length) s t := Stable.slot _ _ (by decide) (by omega)
    have tu : Stable 5 (7 + 8 * q.calls.length) t u := Stable.slot _ _ (by decide) (by omega)
    have small : k < 2^64 := by have sz := Shape.limit_small bounded; omega
    have sub := Dynamic.decrement (src := 3) (dst := 6) (s := t) ⟨6,2⟩ idx small
    have state : State q.sizes u a := (base.slot _ (by decide)).slot _ (by decide)
    have vacant : Vacant u 7 q.calls := (free.slot _ (by decide)).slot _ (by decide)
    have su : ScalarTemps s u := (ScalarTemps.slot s 5 (.flag true)).trans
      (ScalarTemps.slot t 6 (.num .usize k))
    obtain ⟨v,run,arr,keep,clear,temps⟩ := Shape.atIndex_ok (src := 6) (site := 3) (dst := 7) (k := k)
      (grants := grants) bounded safe state (if_pos rfl) arg (by decide) (by decide) (by decide)
      (by omega) vacant
    have dec : v 6 = some (.num .usize k) := (keep 6 (by decide) (.inl (by decide))).trans
      (if_pos rfl)
    let ws := effect grants k x q.calls 3 a
    have pass := prepare_rec arr dec ((keep 4 (by decide) (.inl (by decide))).trans arg)
    have fresh : State q.sizes (initial ws k x) ws :=
      ⟨initial_roots _ _ _,arr.size,arr.live,arr.copyable⟩
    obtain ⟨out,tail,root,_,_,_⟩ := ih fresh rfl rfl (initial_vacant _ _ _ (by decide)) (by omega)
    let ys := sweep q.calls grants 3 x k ws
    have finished := finish_rec v root
    have uv : Stable 5 (7 + 8 * q.calls.length) u v := keep.widen (by decide) (Nat.le_refl _)
    have back : Stable 5 (7 + 8 * q.calls.length) v (restore v ys) :=
      fun _ pos _ => restore_preserves _ _ pos
    refine ⟨restore v ys,?_,root.restore v,st.trans (tu.trans (uv.trans back)),
      clear.keep (fun _ _ => restore_preserves _ _ (by omega)),
      su.trans (temps.trans (fun _ pos => .inl (restore_preserves _ _ pos)))⟩
    rintro (_|f) enough
    · omega
    · simp only [descent,recurse,Dynamic.cmp_gt ⟨6,0⟩ idx]
      change (do
        let a ← (execute ⟨6,2⟩ t (.bind 6 (.binary .sub (.copy 3) (.const (.num .usize 1))))).toOption
        let b ← atIndex q.calls grants 3 6 7 a
        let (saved,input) ← Mixed.prepare b recPlan
        let z ← descent q.calls grants 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [sub]
      change (do
        let b ← atIndex q.calls grants 3 6 7 u
        let (saved,input) ← Mixed.prepare b recPlan
        let z ← descent q.calls grants 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [run]
      change (do
        let (saved,input) ← Mixed.prepare v recPlan
        let z ← descent q.calls grants 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [pass]
      change (descent q.calls grants 1 f (initial ws k x) >>= fun z =>
        Mixed.finish recPlan v z .unit) = _
      have recursive : descent q.calls grants 1 f (initial ws k x) = some out := tail f (by omega)
      rw [recursive]
      exact finished

end Makoto.S1.Chain
