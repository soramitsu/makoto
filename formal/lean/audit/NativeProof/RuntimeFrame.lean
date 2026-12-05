import audit.NativeProof.FrameSource

/-! The production frame is modeled by initialized or uninitialized typed
slots. Each successful update preserves every other slot. The production
validator must supply valid local destinations; resource and diagnostic
details of a rejected operation are outside this relation. -/
namespace NativeProof.RuntimeFrame
open TypeErasure CoreExec

def eraseSlot : Option Value → Val | none => .unset | some v => v.erase
def erase (s : Slots) : Frame := s.map eraseSlot

def Typed (ts : List Ty) (s : Slots) : Prop :=
  s.size = ts.length ∧ ∀ i v t, read s i = some v → ts[i]? = some t → Fits v t

theorem slot_relation (s : Slots) (i : Nat) :
    (read s i).map Value.erase = frameValue (erase s) i := by
  unfold read frameValue erase
  rw [Array.getElem?_map]
  cases x : s[i]? with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some v => cases v <;> rfl

theorem put_erases (s : Slots) (i : Nat) (v : Value) :
    (put s i v).map erase = setLocal (erase s) i v.erase := by
  by_cases h : i < s.size
  · simp [put, setLocal, guard, erase, eraseSlot, h]
  · simp [put, setLocal, guard, erase, h]
    rfl

theorem put_typed (ts : List Ty) (s : Slots) (i : Nat) (v : Value) (t : Ty)
    (ht : Typed ts s) (atTy : ts[i]? = some t) (hv : Fits v t) :
    ∃ next, put s i v = some next ∧ Typed ts next := by
  have within : i < s.size := by
    rw [ht.1]
    exact (List.getElem?_eq_some_iff.mp atTy).choose
  refine ⟨s.setIfInBounds i (some v), by simp [put, within], by simpa using ht.1, ?_⟩
  intro j w u readAt typeAt
  by_cases same : i = j
  · subst j
    unfold read at readAt
    rw [Array.getElem?_setIfInBounds_self_of_lt within] at readAt
    change some v = some w at readAt
    rw [atTy] at typeAt
    cases readAt; cases typeAt
    exact hv
  · apply ht.2 j w u _ typeAt
    simpa [read, same] using readAt

/-- Updating one element, including the final element, retains length and
the 64-bit bound at every index for arrays and slices of arbitrary size. -/
theorem update_fits (ns : List Nat) (t : Ty) (i n : Nat) (before : Fits (.words ns) t)
    (word : n < 2^64) : Fits (.words (ns.set i n)) t := by
  have contents (h : ∀ k ∈ ns, k < 2^64) : ∀ k ∈ ns.set i n, k < 2^64 := by
    intro k hk
    rcases List.mem_or_eq_of_mem_set hk with old | rfl
    · exact h k old
    · exact word
  cases t with
  | array n => exact ⟨by simpa using before.1, contents before.2⟩
  | slice => exact contents before
  | _ => contradiction

theorem bounds_exact (i : Int) (n : Nat) :
    boundsValue i n = if 0 ≤ i ∧ i < (n : Int) then some (.number .size i.toNat) else none := by
  unfold boundsValue
  split <;> split <;> first | rfl | exfalso; omega

theorem bounds_off_by_one (n : Nat) :
    boundsValue n n = none ∧ wrongBounds n n = some (.number .size n) := by
  simp [boundsValue, wrongBounds]

def storeBounds (s : Slots) (dst : Nat) (i : Int) (len : Nat) : Option Slots := do
  let v ← boundsValue i len
  put s dst v

/-- Replay the successful bounds statement to the *original continuation*;
no assumption about the other frame contents, tail, program or fuel. -/
theorem bounds_step (program : Nat → Option Fn) (fuel : Nat) (s next : Slots)
    (dst : Nat) (idx : Operand) (p : Place) (i : Nat) (ns : List Nat) (tail : List Stmt)
    (readIndex : operand (erase s) idx = some (.word i))
    (readArray : readPlace (erase s) p = some (.words ns))
    (ok : storeBounds s dst i ns.length = some next) :
    run program (fuel+1) (erase s) (.bounds dst idx p :: tail) = run program fuel (erase next) tail := by
  by_cases small : i < ns.length
  · have bound : boundsValue i ns.length = some (.number .size i) := by
      simp [boundsValue, Int.not_le.mpr (Int.ofNat_lt.mpr small)]
    have stored : put s dst (.number .size i) = some next := by simpa [storeBounds, bound] using ok
    have written := put_erases s dst (.number .size i)
    rw [stored] at written
    change some (erase next) = setLocal (erase s) dst (.word i) at written
    simp only [run, readIndex, readArray]
    change (guard (i < ns.length) >>= fun _ : Unit => setLocal (erase s) dst (.word i) >>=
      fun n => run program fuel n tail) = _
    rw [← written]
    simp [guard,small]
  · have bound : boundsValue i ns.length = none := by simp [boundsValue, Nat.le_of_not_gt small]
    simp [storeBounds, bound] at ok

/-- Local assignment after an independently established right-hand-side
evaluation, with the actual destination and remaining continuation. -/
theorem let_step (program : Nat → Option Fn) (fuel : Nat) (s next : Slots)
    (d : Nat) (e : Expr) (v : Value) (tail : List Stmt)
    (rhs : expr (erase s) e = some v.erase) (wrote : put s d v = some next) :
    run program (fuel+1) (erase s) (.letv d e :: tail) = run program fuel (erase next) tail := by
  have same := put_erases s d v
  rw [wrote] at same
  change some (erase next) = setLocal (erase s) d v.erase at same
  simp [run,rhs,← same]

private theorem copy_at (s : Slots) (i : Nat) :
    operand (erase s) (.copy i) = (read s i).map Value.erase := (slot_relation s i).symm

private def arr : Val → Option (List Nat) | .words ns => some ns | _ => none
private def num : Val → Option Nat | .word n => some n | _ => none

/-- The whole-local and one-index views admitted by the typed kernel. This
covers out-of-range reads, non-array roots and uninitialized local slots. -/
theorem read_erases (s : Slots) (p : Place) :
    (atPlace s p).map Value.erase = readPlace (erase s) p := by
  rcases p with ⟨base, projection⟩
  cases projection with
  | none => simp [atPlace, readPlace, copy_at]
  | some idx =>
    change _ = (operand (erase s) (.copy base) >>= fun v => arr v >>= fun ns =>
      operand (erase s) (.copy idx) >>= fun b => num b >>= fun i => ns[i]? >>= fun n => some (Val.word n))
    rw [copy_at, copy_at]
    cases hb : read s base with
    | none => simp [atPlace, hb]
    | some x =>
      cases hi : read s idx with
      | none => cases x <;> simp [atPlace, hb, hi, Value.erase, arr]
      | some ix =>
        cases x <;> cases ix <;> simp [atPlace, hb, hi, Value.erase, arr, num]
        rename_i ns _ i
        cases ns[i]? <;> rfl

/-- Complete success/failure and frame equality for local and indexed
writes. The retained arrays contain words; malformed non-word source values
are rejected by this restricted representation before a successful store. -/
theorem write_erases (s : Slots) (p : Place) (v : Value) :
    (writeAt s p v).map erase = writePlace (erase s) p v.erase := by
  rcases p with ⟨base, projection⟩
  cases projection with
  | none => exact put_erases s base v
  | some idx =>
    change _ = (operand (erase s) (.copy base) >>= fun a => arr a >>= fun ns =>
      operand (erase s) (.copy idx) >>= fun b => num b >>= fun i =>
      (guard (i < ns.length) : Option Unit) >>= fun _ =>
      num v.erase >>= fun n => setLocal (erase s) base (.words (ns.set i n)))
    rw [copy_at, copy_at]
    cases hi : read s idx with
    | none =>
      cases hb : read s base with
      | none => simp [writeAt, hi, hb]
      | some v => cases v <;> simp [writeAt, hi, hb, Value.erase, arr]
    | some ix =>
      cases hb : read s base with
      | none => cases ix <;> simp [writeAt, hi, hb]
      | some a =>
        cases a <;> cases ix <;> simp [writeAt, hi, hb, Value.erase, arr, num]
        rename_i ns _ i
        by_cases bound : i < ns.length
        · cases v <;> simp [guard, bound]
          exact put_erases s base _
        · simp [guard, bound]; rfl

/-- Statement-level composition for assignment, including read-before-write
when the new value, array index or destination aliases an existing local. -/
theorem assign_step (program : Nat → Option Fn) (fuel : Nat) (s next : Slots)
    (p : Place) (o : TOp) (v : Value) (tail : List Stmt)
    (get : o.typed (read s) = some v) (set : writeAt s p v = some next) :
    run program (fuel+1) (erase s) (.assign p o.erase :: tail) = run program fuel (erase next) tail := by
  have op := operand_commutes (read s) (erase s) (slot_relation s) o
  rw [get] at op
  have write := write_erases s p v
  rw [set] at write
  simp [run, ← op, ← write]

/-- A successful bounds check writes a properly tagged usize into exactly
the declared destination, even when that local previously had no value. -/
theorem bounds_typed (ts : List Ty) (s next : Slots) (dst i n : Nat) (ht : Typed ts s)
    (dest : ts[dst]? = some .size) (indexWord : i < 2^64)
    (ok : storeBounds s dst i n = some next) : Typed ts next := by
  by_cases small : i < n
  · have eq : boundsValue i n = some (.number .size i) := by
      simp [boundsValue, Int.not_le.mpr (Int.ofNat_lt.mpr small)]
    have wrote : put s dst (.number .size i) = some next := by simpa [storeBounds,eq] using ok
    obtain ⟨out, same, typed⟩ := put_typed ts s dst (.number .size i) .size ht dest
      (by exact ⟨rfl, Or.inl ⟨rfl,indexWord⟩⟩)
    cases Option.some.inj (same.symm.trans wrote)
    exact typed
  · have rejected : boundsValue i n = none := by simp [boundsValue, Nat.le_of_not_gt small]
    simp [storeBounds,rejected] at ok

/-- Every checked assignment in the supported projection fragment preserves
the complete typed frame, including all elements not being overwritten. -/
theorem assign_typed (ts : List Ty) (s next : Slots) (p : Place) (v : Value) (t : Ty)
    (ht : Typed ts s) (target : placeType ts p = some t) (vt : Fits v t)
    (ok : writeAt s p v = some next) : Typed ts next := by
  rcases p with ⟨base, projection⟩
  cases projection with
  | none =>
    have dest : ts[base]? = some t := by simpa [placeType] using target
    obtain ⟨out, wrote, typed⟩ := put_typed ts s base v t ht dest vt
    cases Option.some.inj (wrote.symm.trans ok)
    exact typed
  | some idx =>
    cases layout : ts[base]? with
    | none => simp [placeType, layout] at target
    | some rootTy =>
      have rhsTy : t = .word := by
        simp [placeType, layout, guard] at target
        split at target <;> first | exact (Option.some.inj target).symm | contradiction
      subst t
      cases v with
      | flag _ | words _ => contradiction
      | number tag word =>
        have fit : word < 2^64 := by simpa [Fits, wordType] using vt.2
        cases hx : read s idx with
        | none => simp [writeAt, hx] at ok
        | some x =>
          cases x with
          | flag _ | words _ => simp [writeAt, hx] at ok
          | number _ i =>
            cases ha : read s base with
            | none => simp [writeAt, hx, ha] at ok
            | some a =>
              cases a with
              | flag _ | number _ _ => simp [writeAt, hx, ha] at ok
              | words ns =>
                by_cases small : i < ns.length
                · have wrote : put s base (.words (ns.set i word)) = some next := by
                    simpa [writeAt, hx, ha, guard, small] using ok
                  obtain ⟨out, same, typed⟩ := put_typed ts s base _ rootTy ht layout
                    (update_fits ns rootTy i word (ht.2 base _ rootTy ha layout) fit)
                  cases Option.some.inj (same.symm.trans wrote)
                  exact typed
                · simp [writeAt,hx,ha,guard,small] at ok
                  contradiction

/-- Close the operand premises of bounds_step from the same typed source
frame. The original index and array are read before the destination changes. -/
theorem bounds_from_frame (program : Nat → Option Fn) (fuel : Nat) (s next : Slots)
    (dst : Nat) (idx : TOp) (p : Place) (tag : Ty) (i : Nat) (ns : List Nat) (tail : List Stmt)
    (index : idx.typed (read s) = some (.number tag i)) (array : atPlace s p = some (.words ns))
    (ok : storeBounds s dst i ns.length = some next) :
    run program (fuel+1) (erase s) (.bounds dst idx.erase p :: tail) = run program fuel (erase next) tail := by
  have xi := (operand_commutes (read s) (erase s) (slot_relation s) idx).symm
  have xa := (read_erases s p).symm
  rw [index] at xi
  rw [array] at xa
  exact bounds_step program fuel s next dst idx.erase p i ns tail xi xa ok

end NativeProof.RuntimeFrame
