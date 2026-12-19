import DynamicRun
import DynamicLocal

/-! Reachability at any index. The recursion proof passes the updated
array into a fresh frame before descending, then restores the complete
returned array. The loop proof reuses the current frame at each cut. -/
namespace Makoto.S1.Dynamic
set_option maxHeartbeats 2400000

variable {s : Frame} {xs : List Value} {i l k x : Nat} {m : Mode}

def Form.requires (i : Nat) : Form → Prop
  | .branch _ => True
  | .loop l .. | .recur l .. => i ≤ l

def Form.changes (i j : Nat) : Form → Prop
  | .branch l => i < l ∧ j = i
  | .loop .. | .recur .. => j < i

def Shape.Correct (q : Shape) : Prop :=
  ∀ (s : Frame) (xs : List Value) (i : Nat), s 0 = some (.array xs) → xs.length = q.n → Live xs →
    s 1 = some (.num .usize (i : Nat)) → i < 2^64 → q.form.requires i →
    ∃ t ys, (∀ fuel, i < fuel → q.run s fuel = .ok t) ∧
      t 0 = some (.array ys) ∧ Stable s t ∧ ys.length = xs.length ∧
      ∀ j, (q.form.changes i j → ys[j]? = some (.num .u8 q.x)) ∧
           (¬q.form.changes i j → ys[j]? = xs[j]?)

private theorem fresh {j : Nat} (s : Frame) (v : Value) (h : 2 ≤ j) (u : j < 7) :
    Stable s (setSlot s j (some v)) :=
  ⟨slot_frame _ _ (by omega),fun _ pos => slot_frame _ _ (by omega)⟩

private theorem choose (site dst : Nat) (s : Frame) (b : Bool) :
    flagAt site (setSlot s dst (some (.scalar (.flag b)))) dst = .ok b :=
  flagAt_ok (if_pos rfl)

theorem guarded_ok (first : m.first) (small : x < 256) (fit : l < 2^64)
    (base : s 0 = some (.array xs)) (live : Live xs) (idx : s 1 = some (.num .usize i))
    (size : xs.length ≤ 65535) (cap : m.Covers xs.length l) :
    Complete s i (fun _ => guarded m x l s) (if i < l then xs.set i (.num .u8 x) else xs) := by
  let t := setSlot s 2 (some (.scalar (.flag (decide (i < l)))))
  have fixed : Stable s t := fresh _ _ (by decide) (by decide)
  have read : t 0 = some (.array xs) := base
  have test : guarded m x l s = if decide (i < l) then applyAt m 2 1 3 x t else .ok t := by
    simp only [guarded,cmp_lt ⟨6,0⟩ idx fit,Bind.bind,Except.bind,choose]
    rfl
  by_cases lt : i < l
  · obtain ⟨out,run,arr,keep,_⟩ :=
      applyAt_ok (site := 2) (dst := 3) first small read live (fixed.1.trans idx)
        (Nat.lt_of_lt_of_le lt cap.1) cap.2 size (by decide)
    simp only [lt,if_true,decide_true] at test ⊢
    exact ⟨out,fun _ _ => test.trans run,arr,fixed.trans keep⟩
  · simp only [lt,if_false,decide_false,Bool.false_eq_true] at test ⊢
    exact ⟨t,fun _ _ => test,read,fixed⟩

theorem rounds_ok (first : m.first) (small : x < 256)
    (base : s 0 = some (.array xs)) (live : Live xs) (idx : s 2 = some (.num .usize k))
    (size : xs.length ≤ 65535) (cap : m.Covers xs.length k) :
    Complete s k (fun fuel => rounds m x 1 fuel s) (painted x k xs) := by
  induction k generalizing s xs with
  | zero =>
    let t := setSlot s 3 (some (.scalar (.flag false)))
    refine ⟨t,?_,base,fresh _ _ (by decide) (by decide)⟩
    rintro (_|f) enough
    · omega
    · simp only [rounds,cmp_gt ⟨6,2⟩ idx,Bind.bind,Except.bind,choose]
      rfl
  | succ k ih =>
    let t := setSlot s 3 (some (.scalar (.flag (decide (k+1 > 0)))))
    let u := setSlot t 4 (some (.num .usize k))
    let v := setSlot u 2 (some (.num .usize k))
    have low := cap.1
    have up := cap.2
    have gt : k < 2^64 := by omega
    have sub := decrement (dst := 4) (s := t) (src := 2) ⟨6,3⟩ idx gt
    have set := update_copy (k := k) (dst := 2) (s := u) (src := 4) ⟨6,4⟩ (if_pos rfl)
    have keep : Stable s v := (fresh s _ (j := 3) (by decide) (by decide)).trans
      ((fresh t _ (j := 4) (by decide) (by decide)).trans (fresh u _ (j := 2) (by decide) (by decide)))
    obtain ⟨w,run,arr,fixed,still⟩ := applyAt_ok (s := v) (src := 2) (dst := 5) (site := 5)
      (k := k) first small base live (if_pos rfl) low up size (by decide)
    have next : w 2 = some (.num .usize k) := (still 2 (by decide) (by decide)).trans (if_pos rfl)
    obtain ⟨out,tail,root,frame⟩ := ih arr live.written next (by simpa) (by
      rw [List.length_set]; exact ⟨Nat.le_of_succ_le low,up⟩)
    refine ⟨out,?_,root,keep.trans (fixed.trans frame)⟩
    rintro (_|f) enough
    · omega
    · simp only [rounds,cmp_gt ⟨6,2⟩ idx,Bind.bind,Except.bind,choose]
      change (do
        let a ← execute ⟨6,3⟩ t (.bind 4 (.binary .sub (.copy 2) (.const (.num .usize 1))))
        let b ← execute ⟨6,4⟩ a (.assign ⟨2,[]⟩ (.copy 4))
        rounds m x 1 f (← applyAt m 5 2 5 x b)) = _
      simp only [sub,Bind.bind,Except.bind]
      change (do
        let b ← execute ⟨6,4⟩ u (.assign ⟨2,[]⟩ (.copy 4))
        rounds m x 1 f (← applyAt m 5 2 5 x b)) = _
      simp only [set,Bind.bind,Except.bind]
      change (applyAt m 5 2 5 x v >>= rounds m x 1 f) = _
      rw [run]
      exact tail f (by omega)

theorem descent_ok (first : m.first) (small : x < 256)
    (base : s 0 = some (.array xs)) (live : Live xs) (idx : s 1 = some (.num .usize k))
    (size : xs.length ≤ 65535) (cap : m.Covers xs.length k) :
    Complete s k (fun fuel => descent m x 1 fuel s) (painted x k xs) := by
  induction k generalizing s xs with
  | zero =>
    let t := setSlot s 2 (some (.scalar (.flag false)))
    refine ⟨t,?_,base,fresh _ _ (by decide) (by decide)⟩
    rintro (_|f) enough
    · omega
    · simp only [descent,cmp_gt ⟨6,0⟩ idx,Bind.bind,Except.bind,choose]
      rfl
  | succ k ih =>
    let t := setSlot s 2 (some (.scalar (.flag (decide (k+1 > 0)))))
    let u := setSlot t 3 (some (.num .usize k))
    have low := cap.1
    have up := cap.2
    have gt : k < 2^64 := by omega
    have sub := decrement (dst := 3) (s := t) (src := 1) ⟨6,2⟩ idx gt
    have keep : Stable s u := (fresh s _ (j := 2) (by decide) (by decide)).trans
      (fresh t _ (j := 3) (by decide) (by decide))
    obtain ⟨v,run,arr,fixed,still⟩ := applyAt_ok (s := u) (src := 3) (dst := 4) (site := 3)
      (k := k) first small base live (if_pos rfl) low up size (by decide)
    have next : v 3 = some (.num .usize k) := (still 3 (by decide) (by decide)).trans (if_pos rfl)
    obtain ⟨input,saved,array,argument⟩ := pass_ok arr live.written next
    obtain ⟨out,tail,root,_⟩ := ih array live.written argument (by simpa) (by
      rw [List.length_set]; exact ⟨Nat.le_of_succ_le low,up⟩)
    refine ⟨setSlot v 0 (some (.array (painted x (k+1) xs))),?_,if_pos rfl,
      keep.trans (fixed.trans ⟨rfl,fun _ pos => slot_frame _ _ (by omega)⟩)⟩
    rintro (_|f) enough
    · omega
    · simp only [descent,cmp_gt ⟨6,0⟩ idx,Bind.bind,Except.bind,choose]
      change (do
        let a ← execute ⟨6,2⟩ t (.bind 3 (.binary .sub (.copy 1) (.const (.num .usize 1))))
        let b ← applyAt m 3 3 4 x a
        let z ← descent m x 1 f (← pass b)
        resumeAt b z) = _
      simp only [sub,Bind.bind,Except.bind]
      change (do
        let b ← applyAt m 3 3 4 x u
        let z ← descent m x 1 f (← pass b)
        resumeAt b z) = _
      simp only [run,saved,tail f (by omega),Bind.bind,Except.bind]
      exact resume_ok v root

end Makoto.S1.Dynamic
