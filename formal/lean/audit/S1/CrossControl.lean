import CrossRun
import CrossStep

/-! The loop carries its changed array across each cut. The recursive call
instead copies the next two parameters into a fresh frame and transfers
the whole array on entry and return through the mixed adapter. -/
namespace Makoto.S1.Cross

variable {q : Shape} {s : Frame} {xs : List Value} {x : Int}
    {i k limit src dst : Nat} {grants : Grants}

private theorem source_ok (bounded : q.Bounded) (safe : q.Safe) :
    q.source = .value 2 ∨ q.source = .get 1 0 ∨ q.source = .take 3 ∨ q.source = .drop 2 3 := by
  have wf := bounded.2.2.2.2.2.2
  have offset := safe.2.1
  split at wf <;> grind

theorem Shape.atIndex_ok (site : Nat) (bounded : q.Bounded) (safe : q.Safe)
    (base : s 0 = some (.array xs)) (cells : Cells q xs)
    (idx : s src = some (.num .usize k)) (arg : s 2 = some (.num .u8 x))
    (early : src < dst) (fresh : 2 < dst) (free : q.Free dst s)
    (inside : k + q.gap < q.hi) :
    ∃ t, q.atIndex grants site src dst s = some t ∧
      t 0 = some (.array (q.changed xs k x (grants k))) ∧ Stable q dst s t ∧
      ∀ j, 0 < j → j < dst → t j = s j := by
  have legal := source_ok bounded safe
  have cap := bounded.1
  obtain ⟨pos,_,first,apart,bound,_⟩ := safe
  obtain ⟨t,run,arr,keep,vacant⟩ := Shape.step_ok site (grants k) idx arg base early fresh
    cells.size cells.live cells.copy (by omega) first apart inside bound pos legal free
  have fits : Ty.usize.Fits k := by
    change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
    omega
  have loaded : index s src = some k := by simp [index,idx,Value.num,guard,fits]
  refine ⟨t,by simp [atIndex,loaded,run],arr,?_,fun j lo hi => keep j (by omega) (Or.inl hi)⟩
  exact ⟨keep 1 (by decide) (Or.inl (by omega)),keep 2 (by decide) (Or.inl fresh),
    fun j off => keep j (by omega) (Or.inr off),vacant⟩

private theorem choose (site dst : Nat) (s : Frame) (b : Bool) :
    Dynamic.flagAt site (setSlot s dst (some (.scalar (.flag b)))) dst = .ok b :=
  Dynamic.flagAt_ok (if_pos rfl)

theorem Shape.guarded_ok (bounded : q.Bounded) (safe : q.Safe)
    (base : s 0 = some (.array xs)) (cells : Cells q xs)
    (idx : s 1 = some (.num .usize i)) (arg : s 2 = some (.num .u8 x))
    (free : q.Free 4 s) (cap : limit + q.gap ≤ q.hi) :
    Complete q 4 s i (fun _ => q.guarded grants limit s)
      (if i < limit then q.changed xs i x (grants i) else xs) := by
  let t := setSlot s 3 (some (.scalar (.flag (decide (i < limit)))))
  have frame : Stable q 4 s t := free.localSlot _ (by decide) (by decide)
  have fit : limit < 2^64 := by
    have sz := bounded.1
    have hi := safe.2.2.2.2.1
    omega
  have test : q.guarded grants limit s =
      if i < limit then q.atIndex grants 2 1 4 t else some t := by
    simp [guarded,Dynamic.cmp_lt ⟨6,0⟩ idx fit,choose,Except.toOption,t]
  by_cases taken : i < limit
  · obtain ⟨out,run,arr,keep,_⟩ := Shape.atIndex_ok (s := t) (src := 1) (dst := 4)
      (grants := grants) 2 bounded safe base cells idx arg (by decide) (by decide) frame.free
      (by omega)
    rw [if_pos taken] at test ⊢
    exact ⟨out,fun _ _ => test.trans run,arr,frame.trans keep⟩
  · rw [if_neg taken] at test ⊢
    exact ⟨t,fun _ _ => test,base,frame⟩


theorem Shape.rounds_ok (bounded : q.Bounded) (safe : q.Safe)
    (base : s 0 = some (.array xs)) (cells : Cells q xs)
    (idx : s 3 = some (.num .usize k)) (arg : s 2 = some (.num .u8 x))
    (free : q.Free 6 s) (cap : k + q.gap ≤ q.hi) :
    Complete q 6 s k (fun fuel => q.rounds grants 1 fuel s) (q.sweep grants x k xs) := by
  induction k generalizing s xs with
  | zero =>
    let t := setSlot s 4 (some (.scalar (.flag false)))
    refine ⟨t,?_,base,free.localSlot _ (by decide) (by decide)⟩
    rintro (_|f) enough
    · omega
    · simp [rounds,Dynamic.cmp_gt ⟨6,2⟩ idx,choose,Except.toOption,t]
  | succ k ih =>
    let t := setSlot s 4 (some (.scalar (.flag true)))
    let u := setSlot t 5 (some (.num .usize k))
    let v := setSlot u 3 (some (.num .usize k))
    have st : Stable q 6 s t := free.localSlot _ (by decide) (by decide)
    have tu : Stable q 6 t u := st.free.localSlot _ (by decide) (by decide)
    have uv : Stable q 6 u v := tu.free.localSlot _ (by decide) (by decide)
    have small : k < 2^64 := by
      have sz := bounded.1
      have hi := safe.2.2.2.2.1
      omega
    have sub := Dynamic.decrement (src := 3) (dst := 5) (s := t) ⟨6,3⟩ idx small
    have set := Dynamic.update_copy (src := 5) (dst := 3) (s := u) (k := k) ⟨6,4⟩ (if_pos rfl)
    obtain ⟨w,run,arr,keep,still⟩ := Shape.atIndex_ok (s := v) (src := 3) (dst := 6)
      (grants := grants) (k := k) 5 bounded safe base cells (if_pos rfl) arg (by decide)
      (by decide) uv.free (by omega)
    have dec : w 3 = some (.num .usize k) := (still 3 (by decide) (by decide)).trans (if_pos rfl)
    obtain ⟨out,tail,root,frame⟩ := ih arr cells.changed dec (keep.byte.trans arg) keep.free
      (by omega)
    refine ⟨out,?_,root,st.trans (tu.trans (uv.trans (keep.trans frame)))⟩
    rintro (_|f) enough
    · omega
    · simp only [rounds,Dynamic.cmp_gt ⟨6,2⟩ idx]
      change (do
        let a ← (execute ⟨6,3⟩ t (.bind 5 (.binary .sub (.copy 3) (.const (.num .usize 1))))).toOption
        let b ← (execute ⟨6,4⟩ a (.assign ⟨3,[]⟩ (.copy 5))).toOption
        q.rounds grants 1 f (← q.atIndex grants 5 3 6 b)) = _
      rw [sub]
      change (do
        let b ← (execute ⟨6,4⟩ u (.assign ⟨3,[]⟩ (.copy 5))).toOption
        q.rounds grants 1 f (← q.atIndex grants 5 3 6 b)) = _
      rw [set]
      change (q.atIndex grants 5 3 6 v >>= q.rounds grants 1 f) = _
      rw [run]
      exact tail f (by omega)


theorem Shape.descent_ok (bounded : q.Bounded) (safe : q.Safe)
    (base : s 0 = some (.array xs)) (cells : Cells q xs)
    (idx : s 1 = some (.num .usize k)) (arg : s 2 = some (.num .u8 x))
    (free : q.Free 5 s) (cap : k + q.gap ≤ q.hi) :
    Complete q 5 s k (fun fuel => q.descent grants 1 fuel s) (q.sweep grants x k xs) := by
  induction k generalizing s xs with
  | zero =>
    let t := setSlot s 3 (some (.scalar (.flag false)))
    refine ⟨t,?_,base,free.localSlot _ (by decide) (by decide)⟩
    rintro (_|f) enough
    · omega
    · simp [descent,Dynamic.cmp_gt ⟨6,0⟩ idx,choose,Except.toOption,t]
  | succ k ih =>
    let t := setSlot s 3 (some (.scalar (.flag true)))
    let u := setSlot t 4 (some (.num .usize k))
    have st : Stable q 5 s t := free.localSlot _ (by decide) (by decide)
    have tu : Stable q 5 t u := st.free.localSlot _ (by decide) (by decide)
    have small : k < 2^64 := by
      have sz := bounded.1
      have hi := safe.2.2.2.2.1
      omega
    have sub := Dynamic.decrement (src := 1) (dst := 4) (s := t) ⟨6,2⟩ idx small
    obtain ⟨v,run,arr,keep,still⟩ := Shape.atIndex_ok (s := u) (src := 4) (dst := 5)
      (grants := grants) (k := k) 3 bounded safe base cells (if_pos rfl) arg (by decide)
      (by decide) tu.free (by omega)
    have dec : v 4 = some (.num .usize k) := (still 4 (by decide) (by decide)).trans (if_pos rfl)
    let ws := q.changed xs k x (grants k)
    have live : Cells q ws := cells.changed
    have pass := prepare_rec arr live.live dec (keep.byte.trans arg)
    have vacant : q.Free 5 (initial ws k x) := fun _ =>
      ⟨initial_free _ _ _ (by decide),initial_free _ _ _ (by decide)⟩
    obtain ⟨out,tail,root,_⟩ := ih (s := initial ws k x) rfl live rfl rfl vacant (by omega)
    let ys := q.sweep grants x k ws
    have finished := finish_rec v root live.sweep.live
    refine ⟨setSlot v 0 (some (.array ys)),?_,if_pos rfl,
      st.trans (tu.trans (keep.trans (keep.free.rootSlot _ (by decide))))⟩
    rintro (_|f) enough
    · omega
    · simp only [descent,Dynamic.cmp_gt ⟨6,0⟩ idx]
      change (do
        let a ← (execute ⟨6,2⟩ t (.bind 4 (.binary .sub (.copy 1) (.const (.num .usize 1))))).toOption
        let b ← q.atIndex grants 3 4 5 a
        let (saved,input) ← Mixed.prepare b recPlan
        let z ← q.descent grants 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [sub]
      change (do
        let b ← q.atIndex grants 3 4 5 u
        let (saved,input) ← Mixed.prepare b recPlan
        let z ← q.descent grants 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [run]
      change (do
        let (saved,input) ← Mixed.prepare v recPlan
        let z ← q.descent grants 1 f input
        Mixed.finish recPlan saved z .unit) = _
      rw [pass]
      change (q.descent grants 1 f (initial ws k x) >>= fun z => Mixed.finish recPlan v z .unit) = _
      have recursive : q.descent grants 1 f (initial ws k x) = some out := tail f (by omega)
      rw [recursive]
      exact finished

end Makoto.S1.Cross
