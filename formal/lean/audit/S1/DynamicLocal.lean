import Instructions

/-! Execute the checked usize locals used to select loan paths. The
comparison results are Boolean values stored in the actual guard slots.
Subtraction still uses the machine-word overflow check. -/
namespace Makoto.S1.Dynamic

variable {s : Frame} {src dst k limit : Nat}

private theorem copied (source : s src = some (.num .usize k)) :
    operand s (.copy src) = some (.num .usize k,s) := by
  simp [operand,readSlot,source,Value.num,Value.allowed,guard]

private theorem fits (small : k < 2^64) : Ty.usize.Fits k := by
  change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
  omega

private theorem constant (s : Frame) (small : limit < 2^64) :
    operand s (.const (.num .usize limit)) = some (.num .usize limit,s) := by
  simp [operand,Value.num,Value.literal,fits small]

theorem cmp_lt (loc : Site) (source : s src = some (.num .usize k)) (small : limit < 2^64) :
    execute loc s (.bind dst (.binary .lt (.copy src) (.const (.num .usize limit)))) =
      .ok (setSlot s dst (some (.scalar (.flag (decide (k < limit)))))) := by
  simp only [execute,eval,copied source,constant s small,need,Bind.bind,Except.bind]
  change (Except.ok (setSlot s dst (some (.scalar (.flag (decide ((k : Int) < limit)))))) :
    Except Fault Frame) = _
  simp

theorem cmp_gt (loc : Site) (source : s src = some (.num .usize k)) :
    execute loc s (.bind dst (.binary .gt (.copy src) (.const (.num .usize 0)))) =
      .ok (setSlot s dst (some (.scalar (.flag (decide (k > 0)))))) := by
  simp only [execute,eval,copied source,need,Bind.bind,Except.bind]
  change (Except.ok (setSlot s dst (some (.scalar (.flag (decide ((k : Int) > 0)))))) :
    Except Fault Frame) = _
  simp

theorem decrement (loc : Site) (source : s src = some (.num .usize (k+1 : Nat)))
    (small : k < 2^64) :
    execute loc s (.bind dst (.binary .sub (.copy src) (.const (.num .usize 1)))) =
      .ok (setSlot s dst (some (.num .usize k))) := by
  simp only [execute,eval,copied source,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let n ← checked loc .usize (((k+1 : Nat) : Int) - 1)
      pure (Value.scalar n,s))
    pure (setSlot t dst (some x))) = _
  rw [show (((k+1 : Nat) : Int) - 1 : Int) = k by omega,checked,if_pos (fits small)]
  rfl

theorem init_copy (loc : Site) (source : s src = some (.num .usize k)) :
    execute loc s (.bind dst (.use (.copy src))) = .ok (setSlot s dst (some (.num .usize k))) := by
  simp only [execute,eval,copied source,need,Bind.bind,Except.bind]
  rfl

theorem update_copy (loc : Site) (source : s src = some (.num .usize k)) :
    execute loc s (.assign ⟨dst,[]⟩ (.copy src)) = .ok (setSlot s dst (some (.num .usize k))) := by
  simp only [execute,copied source,need,Bind.bind,Except.bind]
  rfl

end Makoto.S1.Dynamic
