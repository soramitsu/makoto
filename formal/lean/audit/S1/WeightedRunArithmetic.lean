import WeightedRunCode

/-! Each layer copies the decremented counter before multiplying.
The bound on the new sum implies safety of both intermediate results.
The literal weight must fit independently even at counter zero. -/
namespace Makoto.S1.Weighted
open Forest (State Roots Delta Action)

variable {s : Frame} {src dst d n m r : Nat} {l : Layer} {a : Roots} {ns : List Nat}

theorem multiply (loc : Site) (idx : s src = some (.num .usize n))
    (small : m < 2^64) (safe : n*m < 2^64) :
    execute loc s (.bind dst (.binary .mul (.copy src) (.const (.num .usize m)))) =
      .ok (setSlot s dst (some (.num .usize (n*m : Nat)))) := by
  have arg : operand s (.const (.num .usize m)) = some (.num .usize m,s) := by
    simp [operand,Value.num,Value.literal,Forest.fits small]
  simp only [execute,eval,Forest.copied idx,arg,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let y ← checked loc .usize ((n : Int) * m)
      pure (Value.scalar y,s))
    pure (setSlot t dst (some x))) = _
  rw [← Int.natCast_mul,checked,if_pos (Forest.fits safe)]
  rfl

private theorem plus (loc : Site) {i : Nat} (left : s i = some (.num .usize m))
    (right : s src = some (.num .usize n)) (safe : m+n < 2^64) :
    execute loc s (.bind dst (.binary .add (.copy i) (.copy src))) =
      .ok (setSlot s dst (some (.num .usize (m+n : Nat)))) := by
  simp only [execute,eval,Forest.copied left,Forest.copied right,need,Bind.bind,Except.bind]
  change (do
    let (x,t) ← (do
      let y ← checked loc .usize ((m : Int) + n)
      pure (Value.scalar y,s))
    pure (setSlot t dst (some x))) = _
  rw [← Int.natCast_add,checked,if_pos (Forest.fits safe)]
  rfl

theorem accumulate_ok (base : State ns s a) (far : ns.length ≤ r)
    (init : s (r+7*d+3) = some (.num .usize m))
    (counter : s (r+7*d+4) = some (.num .usize n))
    (small : l.weight < 2^64) (fits : l.next m n < 2^64) :
    ∃ w, (∀ (body : Action) cursor, accumulate l r d body s cursor = body w cursor) ∧
      State ns w a ∧ Delta ns.length (r+7*d+7) (r+7*d+11) s w ∧
      w (r+7*d+7) = some (.num .usize n) ∧ w (r+7*d+10) = some (.num .usize (l.next m n)) := by
  let pos := r+7*d
  let t := setSlot s (pos+7) (some (.num .usize n))
  let u := setSlot t (pos+8) (some (.num .usize (n*l.weight : Nat)))
  let v := setSlot u (pos+9) (some (.num .usize (m+l.bias : Nat)))
  let w := setSlot v (pos+10) (some (.num .usize (l.next m n)))
  unfold Layer.next at fits
  have scale := multiply (s := t) (src := pos+7) (dst := pos+8) (n := n) ⟨6,7+9*d⟩
    (if_pos rfl) small (by omega)
  have bias := Forest.compute (s := u) (dst := pos+9) (d := l.bias) ⟨6,8+9*d⟩
    ((slot_frame t _ (by omega)).trans ((slot_frame s _ (by omega)).trans init)) (by omega)
  have total := plus (s := v) (i := pos+9) (src := pos+8) (dst := pos+10)
    (m := m+l.bias) (n := n*l.weight) ⟨6,9+9*d⟩ (if_pos rfl)
    ((slot_frame u _ (by omega)).trans (if_pos rfl)) fits
  refine ⟨w,?_,(((base.slot _ (by omega)).slot _ (by omega)).slot _ (by omega)).slot _ (by omega),
    ?_,?_,if_pos rfl⟩
  · intro body cursor
    dsimp only [t,u,v,pos] at scale bias total
    simp only [accumulate,Dynamic.init_copy _ counter,scale,bias,total,Except.toOption,Bind.bind,
      Option.bind]
    rfl
  · exact (Delta.slot s _ (by omega) (by omega)).trans
      ((Delta.slot t _ (by omega) (by omega)).trans
        ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))
  exact (slot_frame v _ (by omega)).trans ((slot_frame u _ (by omega)).trans
    ((slot_frame t _ (by omega)).trans (if_pos rfl)))

end Makoto.S1.Weighted
