import SignedTreeSyntax
import BlendRunIndex

/-! Read actual counter and signed input slots. Every result is checked
before entering a fresh scalar slot. All six conversions happen before
the allocation, even if the subsequent request is declined. -/
namespace Makoto.S1.SignedTree
open SignedSlice (put atU)
open Forest (Delta)

def Shape.slot (q : Shape) (i : Nat) :=
  if i < q.factors.length then 6+i else q.start+(i-q.factors.length)

def Op.rhs (q : Shape) : Op → Rvalue
  | .count i => .cast (.copy (q.base+3*i)) .i64 false
  | .add x y => .binary .add (.copy (q.slot x)) (.copy (q.slot y))
  | .sub x y => .binary .sub (.copy (q.slot x)) (.copy (q.slot y))
  | .mul x y => .binary .mul (.copy (q.slot x)) (.copy (q.slot y))
  | .div x y => .binary .div (.copy (q.slot x)) (.copy (q.slot y))
  | .rem x y => .binary .rem (.copy (q.slot x)) (.copy (q.slot y))

def Shape.compute (q : Shape) : Frame → Nat → List Op → Option Frame
  | s,_,[] => some s
  | s,i,o::xs => do
    let t ← (execute ⟨6,5*q.loops.length+i⟩ s (.bind (q.start+i) (o.rhs q))).toOption
    q.compute t (i+1) xs

def Shape.indices (q : Shape) (s : Frame) : Nat → Option Frame
  | 0 => some s
  | i+1 => do
    let t ← q.indices s i
    (execute ⟨6,5*q.loops.length+q.ops.length+i⟩ t
      (.bind (q.first+i) (.cast (.copy (q.slot (q.ends.slot i))) .usize false))).toOption

def Shape.prepare (q : Shape) (s : Frame) : Option Frame := do
  let t ← q.compute s 0 q.ops
  q.indices t 6

def Live (q : Shape) (s : Frame) (m : Nat) (h : Nat → Int) :=
  ∀ i < m, s (q.slot i) = some (.num .i64 (h i))

variable {q : Shape} {s : Frame} {ns : Nat → Nat} {c : Nat → Int} {i k l m : Nat}
  {o : Op} {xs : List Op} {x y : Int}

private theorem copied (slot : s k = some (.num .i64 x)) :
    operand s (.copy k) = some (.num .i64 x,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

theorem subtract (site dst : Nat) (a : s k = some (.num .i64 x))
    (b : s l = some (.num .i64 y)) (fit : SignedScale.Word (x-y)) :
    execute ⟨6,site⟩ s (.bind dst (.binary .sub (.copy k) (.copy l))) = .ok (put s dst (x-y)) := by
  simp only [execute,Makoto.S1.eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (v,t) ← (do
      let z ← checked ⟨6,site⟩ .i64 (x-y)
      pure (Value.scalar z,s))
    pure (setSlot t dst (some v))) = _
  rw [checked,if_pos (show Ty.i64.Fits (x-y) from fit)]
  rfl

private theorem domain_ok (d : Divisor x y) :
    ¬ (y = 0 ∨ (Ty.i64.signed = true ∧ x = Ty.i64.min ∧ y = -1)) := by
  rintro (zero | ⟨_,lo,neg⟩)
  · exact d.1 zero
  exact d.2 ⟨lo,neg⟩

theorem divide (site dst : Nat) (a : s k = some (.num .i64 x))
    (b : s l = some (.num .i64 y)) (d : Divisor x y) :
    execute ⟨6,site⟩ s (.bind dst (.binary .div (.copy k) (.copy l))) =
      .ok (put s dst (x.tdiv y)) := by
  simp only [execute,Makoto.S1.eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (v,t) ← (do
      let z ← binary ⟨6,site⟩ .div .i64 x y
      pure (Value.scalar z,s))
    pure (setSlot t dst (some v))) = _
  rw [binary,if_neg (domain_ok d)]
  rfl

theorem remainder (site dst : Nat) (a : s k = some (.num .i64 x))
    (b : s l = some (.num .i64 y)) (d : Divisor x y) :
    execute ⟨6,site⟩ s (.bind dst (.binary .rem (.copy k) (.copy l))) =
      .ok (put s dst (x.tmod y)) := by
  simp only [execute,Makoto.S1.eval,copied a,copied b,need,Bind.bind,Except.bind]
  change (do
    let (v,t) ← (do
      let z ← binary ⟨6,site⟩ .rem .i64 x y
      pure (Value.scalar z,s))
    pure (setSlot t dst (some v))) = _
  rw [binary,if_neg (domain_ok d)]
  rfl

theorem single (site dst : Nat) (ord : o.Good q.loops.length m)
    (ctrs : Counters q s ns) (live : Live q s m c)
    (fit : o.Domain c ∧ SignedScale.Word (o.value ns c)) :
    execute ⟨6,site⟩ s (.bind dst (o.rhs q)) = .ok (put s dst (o.value ns c)) := by
  cases o with
  | count j => exact Blend.toSigned site dst (ctrs j ord) fit.2
  | add x y => exact Blend.add site dst (live x ord.1) (live y ord.2) fit.2
  | sub x y => exact subtract site dst (live x ord.1) (live y ord.2) fit.2
  | mul x y => exact Blend.multiply site dst (live x ord.1) (live y ord.2) fit.2
  | div x y => exact divide site dst (live x ord.1) (live y ord.2) fit.1
  | rem x y => exact remainder site dst (live x ord.1) (live y ord.2) fit.1

theorem slot_before (early : k < q.factors.length+i) : q.slot k < q.start+i := by
  unfold Shape.slot Shape.start Shape.base
  split <;> omega

theorem compute_ok (ord : Ordered q.loops.length (q.factors.length+i) xs)
    (ctrs : Counters q s ns) (live : Live q s (q.factors.length+i) c)
    (fit : Checked ns c (q.factors.length+i) xs) :
    ∃ t, q.compute s i xs = some t ∧ Delta 0 (q.start+i) (q.start+i+xs.length) s t ∧
      Live q t (q.factors.length+i+xs.length) (eval ns c (q.factors.length+i) xs) := by
  induction xs generalizing i s c with
  | nil => exact ⟨s,rfl,Delta.refl,live⟩
  | cons o xs ih =>
    rw [Ordered] at ord
    rw [Checked] at fit
    let t := put s (q.start+i) (o.value ns c)
    have ct : Counters q t ns := by
      intro j lt
      exact (slot_frame _ _ (by unfold Shape.start; omega)).trans (ctrs j lt)
    have next : Live q t (q.factors.length+i+1) (advance ns c (q.factors.length+i) o) := by
      intro j lt
      by_cases eq : j = q.factors.length+i
      · subst j
        simp [Shape.slot,t,put,setSlot,advance,show ¬ q.factors.length + i < q.factors.length by omega]
      rw [advance,if_neg eq]
      exact (slot_frame _ _ (Nat.ne_of_lt (slot_before (q := q) (i := i) (by omega)))).trans
        (live j (by omega))
    obtain ⟨u,run,d,after⟩ := ih (i := i+1) ord.2 ct next fit.2
    refine ⟨u,?_,?_,?_⟩
    · simp only [Shape.compute,single _ _ ord.1 ctrs live fit.1,Except.toOption,Option.bind_eq_bind,
        Option.bind]
      exact run
    · exact (Delta.slot _ _ (Nat.le_refl _) (by simp)).trans (d.widen (by omega)
        (by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]))
    rw [eval,List.length_cons,show q.factors.length+i+(xs.length+1) =
      q.factors.length+(i+1)+xs.length by omega]
    exact after

theorem indices_ok (b : q.Bounded) (live : Live q s (q.factors.length+q.ops.length) c)
    (ok : q.Casts c) : ∀ n ≤ 6, ∃ t, q.indices s n = some t ∧ Delta 0 q.first (q.first+n) s t ∧
      ∀ j < n, t (q.first+j) = some (.num .usize (c (q.ends.slot j)).toNat) := by
  intro n le
  induction n with
  | zero => exact ⟨s,rfl,Delta.refl,by simp⟩
  | succ j ih =>
    obtain ⟨v,run,d,slots⟩ := ih (by omega)
    have mem := List.mem_range.mpr (show j < 6 by omega)
    have lt := b.2.2.2.2.2.2.2 j mem
    have typed := ok j mem
    have src := (d.off _ (Nat.zero_le _) (.inl (slot_before lt))).trans (live _ lt)
    have cast := SignedSlice.cast_ok (5*q.loops.length+q.ops.length+j) (q.first+j) src typed.1
      (by unfold Projection.Word at typed; omega)
    refine ⟨atU v (q.first+j) (c (q.ends.slot j)).toNat,
      by simp [Shape.indices,run,cast,Except.toOption],
      (d.widen (by omega) (by omega)).trans (Delta.slot _ _ (by omega) (by omega)),?_⟩
    intro r h
    by_cases eq : r = j
    · subst r
      simp [atU,setSlot]
    exact (slot_frame _ _ (by omega)).trans (slots r (by omega))

theorem run_ok (b : q.Bounded) (safe : q.Safe) (cnt : q.Counts ns) (inp : q.Input c)
    (args : Args q s c) (ctrs : Counters q s ns) :
    ∃ t, q.prepare s = some t ∧ Delta 0 q.start q.dst s t ∧ Slots q t (q.values ns c) := by
  obtain ⟨checked,casts,_⟩ := safe ns c cnt inp
  have live : Live q s q.factors.length c := by
    intro j lt
    rw [Shape.slot,if_pos lt]
    exact args j lt
  obtain ⟨t,run,d,h⟩ := compute_ok (i := 0) b.2.2.2.2.2.2.1 ctrs live checked
  obtain ⟨u,out,e,slots⟩ := indices_ok b h casts 6 (Nat.le_refl _)
  refine ⟨u,by simp [Shape.prepare,run,out],(d.widen (by omega) ?_).trans (e.widen ?_ (Nat.le_refl _)),
    slots 0 (by decide),slots 1 (by decide),slots 2 (by decide),slots 3 (by decide),
    slots 4 (by decide),slots 5 (by decide)⟩ <;> simp only [Shape.dst,Shape.first] <;> omega

end Makoto.S1.SignedTree
