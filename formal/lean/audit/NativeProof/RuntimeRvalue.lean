import audit.NativeProof.RuntimeFrame
import audit.NativeProof.RuntimeBits

/-! Typed successful evaluation rules for the complete rvalue subset used by
the actual kernel. Every rule determines its result from the operands. -/
namespace NativeProof.RuntimeRvalue
open TypeErasure CoreExec RuntimeFrame

inductive Binary : Bin → Value → Value → Value → Prop
  | eqv (neq : Bool) (tag : Ty) (a b : Value) (ha : Fits a tag) (hb : Fits b tag) :
      Binary (if neq then .ne else .eq) a b (.flag (RuntimeWord.equalValue neq (a == b)))
  | ordered (op : Bin) (order : RuntimeWord.Relation)
      (select : (op,order) ∈ [(.lt,.lt),(.le,.le),(.gt,.gt)])
      (tag : Ty) (a b : Nat) :
      Binary op (.number tag a) (.number tag b) (.flag (RuntimeWord.ordered order a b))
  | arithmetic (op : RuntimeWord.Op) (t : Ty) (a b : Nat) (z : Int)
      (wa : a < 2^64) (wb : b < 2^64) (ok : RuntimeWord.execute op a b = some z) :
      Binary (RuntimeWord.gate op) (.number t a) (.number t b) (.number t z.toNat)
  | divide (t : Ty) (a b : Nat) (wa : a < 2^64) (nonzero : b ≠ 0) :
      Binary .div (.number t a) (.number t b) (.number t (a / b))
  | shift (t : Ty) (a b : Nat) (wa : a < 2^64) (valid : b < 64) :
      Binary .shr (.number t a) (.number .shift b) (.number t (a >>> b))
  | mask (t : Ty) (a b : Nat) (wa : a < 2^64) :
      Binary .mask (.number t a) (.number t b) (.number t (a &&& b))

theorem divide_from_source (t : Ty) (a b : Nat) (z : Int) (wa : a < 2^64)
    (actual : RuntimeBits.divide a b = some z) :
    Binary .div (.number t a) (.number t b) (.number t z.toNat) := by
  rw [RuntimeBits.division] at actual
  split at actual
  · contradiction
  · rename_i nonzero
    cases Option.some.inj actual
    exact .divide t a b wa nonzero

theorem shift_from_source (t : Ty) (a b : Nat) (z : Int) (wa : a < 2^64)
    (actual : RuntimeBits.shift a b = some z) :
    Binary .shr (.number t a) (.number .shift b) (.number t z.toNat) := by
  rw [RuntimeBits.shifting] at actual
  split at actual
  · rename_i within
    cases Option.some.inj actual
    exact .shift t a b wa within
  · contradiction

theorem mask_from_source (t : Ty) (a b : Nat) (wa : a < 2^64) (wb : b < 2^64) :
    Binary .mask (.number t a) (.number t b) (.number t (RuntimeBits.mask a b).toNat) := by
  rw [RuntimeBits.masking a b wa wb]
  exact .mask t a b wa

private def word (n : Nat) : Option Val := do guard (n < 2^64); return .word n

theorem binary_erases (h : Binary op a b value) :
    binary op a.erase b.erase = some value.erase := by
  cases h with
  | eqv neg t a b ha hb =>
    have iff := erased_equal_iff t a b ha hb
    have same : (a.erase == b.erase) = (a == b) := by
      by_cases eq : a=b
      · subst b; simp
      · rw [beq_eq_false_iff_ne.mpr (mt iff.mp eq), beq_eq_false_iff_ne.mpr eq]
    cases neg
    · exact congrArg (fun q => some (Val.flag q)) same
    · exact congrArg (fun q => some (Val.flag (!q))) same
  | ordered op order sel t a b =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sel
    rcases sel with h | h | h <;> cases h
    · exact (RuntimeWord.ordered_comparison .lt a b).symm
    · exact (RuntimeWord.ordered_comparison .le a b).symm
    · exact (RuntimeWord.ordered_comparison .gt a b).symm
  | arithmetic op t a b z wa wb ok =>
    have h := (RuntimeWord.agrees op a b wa wb).2.symm
    rw [ok] at h
    exact h
  | divide t a b wa nonzero =>
    change ((guard (b ≠ 0) : Option Unit) >>= fun _ => word (a/b)) = _
    have within := Nat.lt_of_le_of_lt (Nat.div_le_self a b) wa
    simp [guard, nonzero, word, within, Value.erase]
  | shift t a b wa valid =>
    change ((guard (b < 64) : Option Unit) >>= fun _ => word (a >>> b)) = _
    have within := Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) wa
    simp [guard, valid, word, within, Value.erase]
  | mask t a b wa =>
    change word (a &&& b) = _
    have within : a &&& b < 2^64 := Nat.lt_of_le_of_lt Nat.and_le_left wa
    simp [word,guard,within,Value.erase]

def readWord (s : Slots) (o : TOp) : Option Nat := do
  let .number .word n ← o.typed (read s) | none
  return n

inductive Eval (s : Slots) : TExpr → Value → Prop
  | use (h : o.typed (read s) = some v) : Eval s (.use o) v
  | binary (a : x.typed (read s) = some v) (b : y.typed (read s) = some w)
      (result : Binary op v w z) : Eval s (.binary op x y) z
  | boolNot (h : o.typed (read s) = some (.flag b)) : Eval s (.neg o) (.flag (!b))
  | load (h : atPlace s p = some v) : Eval s (.load p) v
  | len (h : atPlace s p = some (.words xs)) (fits : xs.length < 2^64) :
      Eval s (.len p) (.number .size xs.length)
  | array (h : xs.mapM (readWord s) = some vs) : Eval s (.array xs) (.words vs)
  | repeated (h : readWord s o = some n) : Eval s (.repeat o count) (.words (List.replicate count n))

private theorem operand_ok {o : TOp} {v : Value} (h : o.typed (read s) = some v) : operand (erase s) o.erase = some v.erase := by
  have rel := (operand_commutes (read s) (erase s) (slot_relation s) o).symm
  rw [h] at rel
  exact rel

private def num : Val → Option Nat | .word n => some n | _ => none

private theorem scalar (s : Slots) (o : TOp) (h : readWord s o = some n) :
    (operand (erase s) o.erase >>= num) = some n := by
  cases readV : o.typed (read s) with
  | none => simp [readWord, readV] at h
  | some v =>
    have proj := operand_ok readV
    rw [proj]
    cases v with
    | flag _ | words _ => simp [readWord, readV] at h
    | number t b =>
      cases t <;> simp [readWord, readV] at h
      cases h
      rfl

private theorem array_values (s : Slots) (xs : List TOp) (ns : List Nat)
    (h : xs.mapM (readWord s) = some ns) :
    (xs.map TOp.erase).mapM (fun x => operand (erase s) x >>= num) = some ns := by
  induction xs generalizing ns with
  | nil => exact h
  | cons o os ih =>
    cases a : readWord s o with
    | none => simp [List.mapM_cons, a] at h
    | some n =>
      cases b : os.mapM (readWord s) with
      | none => simp [List.mapM_cons,a,b] at h
      | some tail =>
        simp [List.mapM_cons,a,b] at h; subst ns
        simp only [List.map_cons,List.mapM_cons]
        rw [scalar s o a, ih tail b]
        rfl

theorem eval_erases (h : Eval s e v) : expr (erase s) e.erase = some v.erase := by
  cases h with
  | use h => exact operand_ok h
  | binary a b result =>
    simp only [TExpr.erase,expr,operand_ok a,operand_ok b]
    exact binary_erases result
  | boolNot h =>
    simp only [TExpr.erase,expr,operand_ok h]
    rfl
  | load h => exact (read_erases _ _).symm.trans (by rw [h]; rfl)
  | len h fits =>
    have rh := (read_erases _ _).symm.trans (congrArg (Option.map Value.erase) h)
    simp only [TExpr.erase,expr,rh]
    change word _ = _
    simp [word,guard,fits,Value.erase]
  | array h =>
    have vals := array_values _ _ _ h
    rename_i vs xs
    change ((xs.map TOp.erase).mapM (fun o => operand (erase s) o >>= num) >>= fun ns => some (Val.words ns)) = _
    rw [vals]
    rfl
  | repeated h =>
    rename_i o n count
    have v := scalar _ _ h
    change (operand (erase s) o.erase >>= fun x => num x >>= fun w => some (Val.words (List.replicate count w))) = _
    cases x : operand (erase s) o.erase with
    | none => simp [x] at v
    | some w =>
      cases w <;> simp [x,num] at v
      subst n
      rfl

end NativeProof.RuntimeRvalue
