import DataArithmeticExpandTerms

/-! Low-half extraction, joining two unsigned halves, and repeated
    exclusive-or for arbitrary machine widths. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Expansion
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
theorem cancelled {x : Int} {w : Nat} {s : Bool} (ok : Fits s w x) (y : Int) :
    bitwise .bxor w s (bitwise .bxor w s x y) y = x := by
  simp only [bitwise,reread,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,Full.stored ok]

theorem masked (x : Int) (k : Nat) :
    bitwise .band (k+k) false x (2^k-1) = x % 2^k := by
  have pos := Full.power k
  have big : (2:Int)^k ≤ 2^(k+k) := by
    rw [Int.pow_add]
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2:Int)^k by omega)
      (show 0 ≤ (2:Int)^k by omega)
  have valid : 0 ≤ (2:Int)^k-1 ∧ (2:Int)^k-1 < 2^(k+k) := by omega
  have mask : ((2^k-1 : Int) % 2^(k+k)).toNat = 2^k-1 := by
    rw [Int.emod_eq_of_lt valid.1 valid.2,← castPower k]
    omega
  change ((BitVec.ofInt (k+k) x &&& BitVec.ofInt (k+k) (2^k-1)).toNat : Int) = _
  rw [BitVec.toNat_and,BitVec.toNat_ofInt,BitVec.toNat_ofInt,castPower,mask,
    Nat.and_two_pow_sub_one_eq_mod]
  have lo : 0 ≤ x % 2^(k+k) := Int.emod_nonneg _ (by omega)
  have nat : ((2:Int)^k).toNat = 2^k := by rw [← castPower,Int.toNat_natCast]
  have div : (2:Int)^k ∣ 2^(k+k) := ⟨2^k,by rw [Int.pow_add]⟩
  rw [← nat,← Int.toNat_emod lo (by omega),Int.emod_emod_of_dvd x div,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

theorem joined {x y : Int} {k : Nat} (a : Fits false k x) (b : Fits false k y) :
    bitwise .bor (k+k) false x (y * 2^k) = x + 2^k * y := by
  simp only [Fits,Bool.false_eq_true,if_false] at a b
  have pos := Full.power k
  have big : (2:Int)^k ≤ 2^(k+k) := by
    rw [Int.pow_add]
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2:Int)^k by omega)
      (show 0 ≤ (2:Int)^k by omega)
  have lo : 0 ≤ y * 2^k := Int.mul_nonneg b.1 (by omega)
  have hi : y * 2^k < 2^(k+k) := by
    rw [Int.pow_add]
    exact Int.mul_lt_mul_of_pos_right b.2 pos
  have fits : x.toNat < 2^k := by have := castPower k; omega
  have shift : (y * 2^k).toNat = 2^k * y.toNat := by
    rw [Int.mul_comm,← castPower,Int.toNat_mul (by omega) b.1,Int.toNat_natCast]
  change ((BitVec.ofInt (k+k) x ||| BitVec.ofInt (k+k) (y * 2^k)).toNat : Int) = _
  rw [BitVec.toNat_or,BitVec.toNat_ofInt,BitVec.toNat_ofInt,castPower,
    Int.emod_eq_of_lt a.1 (by omega),Int.emod_eq_of_lt lo hi,shift,Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt fits y.toNat]
  simp only [Int.natCast_add,Int.natCast_mul,castPower,Int.toNat_of_nonneg a.1,
    Int.toNat_of_nonneg b.1,Int.add_comm]
end

/-! Follow checked value equalities to machine words and transfer exact
    range hypotheses across the same equalities. Exhausted depth retains the term. -/
section
def resolve (hs : List Term) : Nat → Term → Term
  | 0,t => t
  | n+1,.var x =>
    let next := Receipts.Limits.lookupValue (.var x) hs
    if next == .var x then next else resolve hs n next
  | n+1,.word op w s x y => .word op w s (resolve hs n x) (resolve hs n y)
  | n+1,.bin op x y => .bin op (resolve hs n x) (resolve hs n y)
  | n+1,.node ty l args => .node ty l (resolve hs n args)
  | n+1,.cons x y => .cons (resolve hs n x) (resolve hs n y)
  | n+1,.get ty x y => select ty (resolve hs n x) (resolve hs n y)
  | _+1,t => t

def bounded (hs : List Term) (n : Nat) (t : IntTy) (x : Term) : Bool :=
  hs.any fun h => match h with
    | .bin .and (.bin .le _ a) _ => decide (h = a.range t ∧ resolve hs n a = x)
    | _ => false

variable {p : Schema.Program} [Meaning] {ρ : Valuation} {hs : List Term}
    {n : Nat} {t : IntTy} {x : Term}

theorem resolved (facts : Receipts.Agreement.TrueAt p ρ hs) (fuel : Nat) (a : Term) :
    (resolve hs fuel a).val p ρ = a.val p ρ := by
  fun_induction resolve hs fuel a
  · rfl
  · exact Receipts.Limits.found facts _
  · rename_i ih
    rw [ih,Receipts.Limits.found facts]
  all_goals simp [selected, *]

theorem boundedValue (facts : Receipts.Agreement.TrueAt p ρ hs)
    (ok : bounded hs n t x = true) :
    Fits (Data.signed t) (Data.bits t) (x.val p ρ).num := by
  obtain ⟨h,mem,pass⟩ := List.any_eq_true.mp ok
  split at pass <;> try contradiction
  obtain ⟨same,rfl⟩ := of_decide_eq_true pass
  rw [resolved facts]
  exact (rangeEq _ _).mp (rangeHolds.mp (same ▸ facts _ mem))
end

/-! Check repeated exclusive-or with an unchanged right operand and a
    proved range for the scalar that is recovered. -/
section
def reverseWord (x y : Term) (t : IntTy) :=
  let step := fun a => Term.word .bxor (Data.bits t) (Data.signed t) a y
  step (step x)

def cancel (vs : List Var) (hs : List Term) (left right : Term) : Bool :=
  match left with
  | .word .bxor _ _ _ key => vs.any fun v => match v.ty with
    | .Int t => decide (right = .var v.name ∧ right.range t ∈ hs ∧ left = reverseWord right key t)
    | _ => false
  | _ => false

variable {p : Schema.Program} [Meaning] {ρ : Valuation} {hs : List Term}
    {vs : List Var} {a b : Term}

theorem canceledValue (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (ok : cancel vs hs a b = true) :
    a.val p ρ = b.val p ρ := by
  unfold cancel at ok
  split at ok <;> try contradiction
  obtain ⟨v,mem,pass⟩ := List.any_eq_true.mp ok
  split at pass <;> try contradiction
  rename_i t ty
  obtain ⟨rfl,range,eq⟩ := of_decide_eq_true pass
  rw [eq]
  have bound := (rangeEq _ _).mp (rangeHolds.mp (facts _ range))
  have fit := typed v mem
  rw [ty] at fit
  simp only [reverseWord,Term.valWord,Term.valVar,Image.numInt] at bound ⊢
  rw [cancelled bound]
  generalize value : ρ v.name = d at fit ⊢
  cases fit
  rfl
end

/-! Match unsigned half-word arithmetic at all supported widths. The
    join rule requires both proved bounds. The mask rule needs none. -/
section
def half (hs : List Term) (n : Nat) (t : IntTy) (a b : Term) :=
  let k := Data.bits t
  match a with
  | .word .band _ false x _ =>
    decide (a = Term.word .band (k+k) false x (.int (2^k-1)) ∧ b = Term.bin .mod x (.int (2^k)))
  | .word .bor _ false x (.bin .mul y _) =>
    decide (Data.signed t = false ∧
      a = Term.word .bor (k+k) false x (.bin .mul y (.int (2^k))) ∧
      b = Term.bin .add x (.bin .mul (.int (2^k)) y)) &&
        bounded hs n t x && bounded hs n t y
  | _ => false

def word (n : Nat) (vs : List Var) (hs : List Term) : Term → Bool
  | .bin .eq x y =>
    let a := resolve hs n x
    let b := resolve hs n y
    decide (a = b) || cancel vs hs a b ||
      [IntTy.U8,.U16,.U32,.U64].any fun t => half hs n t a b
  | _ => false

variable {p : Schema.Program} [Meaning] {ρ : Valuation} {hs : List Term}
    {n : Nat} {t : IntTy} {vs : List Var} {a b : Term}

theorem halves (facts : Receipts.Agreement.TrueAt p ρ hs) (ok : half hs n t a b = true) :
    a.val p ρ = b.val p ρ := by
  simp only [half] at ok
  split at ok <;> try contradiction
  · obtain ⟨left,rfl⟩ := of_decide_eq_true ok
    rw [left]
    simp only [Term.valWord,Term.valInt,Image.numInt,Term.valBin,numeric,masked]
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨unsigned,left,rfl⟩,first⟩,second⟩ := ok
  have x := boundedValue facts first
  have y := boundedValue facts second
  rw [unsigned] at x y
  rw [left]
  simp only [Term.valWord,Term.valInt,Image.numInt,Term.valBin,numeric,joined x y]

theorem wordHolds (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (ok : word n vs hs a = true) :
    a.holds p ρ := by
  unfold word at ok
  split at ok <;> try contradiction
  rename_i x y
  rw [Term.holdsEq,← resolved facts n x,← resolved facts n y]
  simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with (same | again) | ⟨_,_,pair⟩
  · rw [same]
  · exact canceledValue typed facts again
  exact halves facts pair
end

#print axioms cancelled
#print axioms masked
#print axioms joined
#print axioms resolved
#print axioms boundedValue
#print axioms canceledValue
#print axioms halves
#print axioms wordHolds
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Expansion
