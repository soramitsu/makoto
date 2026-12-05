import audit.NativeProof.RuntimeEval

/-! The value-producing binary dispatch, independently of the proof it
attaches. This second evaluator has only the checks in the Rust arms. -/
namespace NativeProof.RuntimeOperators
open CoreExec TypeErasure RuntimeEval

private def numeric (op : Bin) (a b : Value) : Option Value := do
  let .number t x := a | none
  let .number _ y := b | none
  let number := fun z : Int => Value.number t z.toNat
  match op with
  | .lt => return .flag (RuntimeWord.ordered .lt x y)
  | .le => return .flag (RuntimeWord.ordered .le x y)
  | .gt => return .flag (RuntimeWord.ordered .gt x y)
  | .add => (RuntimeWord.execute .add x y).map number
  | .sub => (RuntimeWord.execute .sub x y).map number
  | .mul => (RuntimeWord.execute .mul x y).map number
  | .div => (RuntimeBits.divide x y).map number
  | .shr => (RuntimeBits.shift x y).map number
  | .mask => return number (RuntimeBits.mask x y)
  | .eq | .ne => none

def source (op : Bin) (a b : Value) : Option Value :=
  match op with
  | .eq => some (.flag (RuntimeWord.equalValue false (a == b)))
  | .ne => some (.flag (RuntimeWord.equalValue true (a == b)))
  | _ => numeric op a b

theorem common_tag (t : Ty) (a b : Value) (ha : Fits a t) (hb : Fits b t) :
    Fits a (tag a) ∧ Fits b (tag a) := by
  cases t <;> cases a <;> cases b <;> simp_all [Fits,tag,wordType]

theorem equality (ne : Bool) (a b : Value) (t : Ty) (ha : Fits a t) (hb : Fits b t) :
    (bin (if ne then .ne else .eq) a b).map Subtype.val = source (if ne then .ne else .eq) a b := by
  obtain ⟨aOk,bOk⟩ := common_tag _ _ _ ha hb
  cases ne <;> simp [bin, equal, aOk,bOk,source]

private theorem arith_value (op : RuntimeWord.Op) (t : Ty) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    (arith op t a b ha hb).unattach = (RuntimeWord.execute op a b).map (fun z => Value.number t z.toNat) :=
  certified_value (P := RuntimeRvalue.Binary (RuntimeWord.gate op) (.number t a) (.number t b))
    (fun z : Int => .number t z.toNat) (RuntimeWord.execute op a b)
    (fun z ok => .arithmetic op t a b z ha hb ok)

theorem scalar (op : Bin) (t : Ty) (wt : wordType t = true) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (nonshift : op ≠ .shr) :
    (bin op (.number t a) (.number t b)).map Subtype.val = source op (.number t a) (.number t b) := by
  have aOk : Fits (.number t a) t := ⟨rfl, Or.inl ⟨wt,ha⟩⟩
  have bOk : Fits (.number t b) t := ⟨rfl, Or.inl ⟨wt,hb⟩⟩
  cases op with
  | eq => exact equality false _ _ t aOk bOk
  | ne => exact equality true _ _ t aOk bOk
  | shr => contradiction
  | add => simp only [bin,dif_pos ha,dif_pos hb]; exact arith_value .add t a b ha hb
  | sub => simp only [bin,dif_pos ha,dif_pos hb]; exact arith_value .sub t a b ha hb
  | mul => simp only [bin,dif_pos ha,dif_pos hb]; exact arith_value .mul t a b ha hb
  | lt | le | gt | mask => simp only [bin,dif_pos ha,dif_pos hb]; rfl
  | div =>
    simp only [bin,dif_pos ha,dif_pos hb]
    exact certified_value (P := RuntimeRvalue.Binary .div (.number t a) (.number t b))
      (fun z : Int => .number t z.toNat) (RuntimeBits.divide a b)
      (fun z h => RuntimeRvalue.divide_from_source t a b z ha h)

theorem shifted (t : Ty) (a b : Nat) (ha : a < 2^64) :
    (bin .shr (.number t a) (.number .shift b)).map Subtype.val =
    source .shr (.number t a) (.number .shift b) := by
  simp only [bin,dif_pos ha]
  exact certified_value (P := RuntimeRvalue.Binary .shr (.number t a) (.number .shift b))
    (fun z : Int => .number t z.toNat) (RuntimeBits.shift a b)
    (fun z h => RuntimeRvalue.shift_from_source t a b z ha h)

private theorem word_payload (v : Value) (t : Ty) (word : wordType t = true) (ok : Fits v t) :
    ∃ n, v = .number t n ∧ n < 2^64 := by
  cases t <;> cases v <;> simp_all [Fits,wordType]

private theorem shift_payload (v : Value) (ok : Fits v .shift) : ∃ n, v = .number .shift n := by
  cases v <;> simp_all [Fits,wordType]

private theorem eq_typed (a b : Ty) (neg : Bool) (result : Ty)
    (ok : binaryType (if neg then .ne else .eq) a b = some result) : a = b := by
  by_cases h : a=b
  · exact h
  · cases neg <;> simp [binaryType,guard,h] at ok <;> contradiction

/-- Projection onto ordinary values is exact on any two operands admitted by
the Core type checker. Arithmetic faults, bad shifts and division by zero
are included, as are array inputs of arbitrary length. -/
theorem typed (op : Bin) (a b : Value) (ta tb out : Ty)
    (ha : Fits a ta) (hb : Fits b tb) (ok : binaryType op ta tb = some out) :
    (bin op a b).map Subtype.val = source op a b := by
  cases op with
  | eq =>
    cases eq_typed ta tb false out ok
    exact equality false a b ta ha hb
  | ne =>
    cases eq_typed ta tb true out ok
    exact equality true a b ta ha hb
  | shr =>
    by_cases h : wordType ta && tb == .shift
    · obtain ⟨w,e⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl := beq_iff_eq.mp e
      obtain ⟨x,rfl,hx⟩ := word_payload _ _ w ha
      obtain ⟨y,rfl⟩ := shift_payload _ hb
      exact shifted _ _ _ hx
    · simp [binaryType,guard,h] at ok
      contradiction
  | add | sub | mul | div | mask | gt | lt | le =>
    by_cases h : wordType ta && ta == tb
    · obtain ⟨w,e⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl := beq_iff_eq.mp e
      obtain ⟨x,rfl,hx⟩ := word_payload _ _ w ha
      obtain ⟨y,rfl,hy⟩ := word_payload _ _ w hb
      exact scalar _ ta w x y hx hy (by intro z; cases z)
    · simp [binaryType,guard,h] at ok
      contradiction

end NativeProof.RuntimeOperators
