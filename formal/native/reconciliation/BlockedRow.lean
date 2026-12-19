import BlockedTotals

/-! Row-level bridge from the unsigned NEON masks in blocked.h to the
validation and credit rules of record_one. Column loads, lane selection
and the lowering to machine instructions remain separate checks. -/
namespace NiuePay.BlockedRow
open BlockedTotals
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev U8 := BitVec 8

structure Raw where
  k : U8
  s : U64
  c : U64
  w : U64
  n : U64
  ac : U64
  af : U64
  f : U8

def maintBits (f : U8) : Bool :=
  !(f.toNat % 2 == 1) && !(f.toNat / 2 % 2 == 1) && f.toNat / 4 % 2 == 1

def payBits (f : U8) : Bool :=
  f.toNat / 2 % 2 == 1 && f.toNat % 2 == 1 &&
    !(f.toNat / 4 % 2 == 1) && f.toNat / 8 % 2 == 1

def conserved (r : Raw) : Prop := r.s.toNat = r.c.toNat + r.w.toNat
def sumOK (r : Raw) : Prop := r.c.toNat ≤ 18446744073709551615 - r.w.toNat ∧ r.c+r.w = r.s
def maintOK (r : Raw) : Prop := r.n = 0#64 ∧ maintBits r.f = true
def payOK (r : Raw) : Prop :=
  r.n ≠ 0#64 ∧ r.ac = r.n ∧ r.af = r.c ∧ payBits r.f = true
instance (r : Raw) : Decidable (conserved r) := by unfold conserved; infer_instance
instance (r : Raw) : Decidable (sumOK r) := by unfold sumOK; infer_instance
instance (r : Raw) : Decidable (maintOK r) := by unfold maintOK; infer_instance
instance (r : Raw) : Decidable (payOK r) := by unfold payOK; infer_instance

/-- Validation before either kind of overflow check. The payment and
unknown-tag arms explicitly guard addition before testing the sum. -/
def code (r : Raw) : Nat :=
  if r.k = 0#8 then
    if r.s-r.c = r.w ∧ ¬r.s < r.c then (if maintOK r then 0 else 2) else 1
  else if r.k = 1#8 then
    if r.w = 0#64 then
      if r.s = r.c then (if payOK r then 0 else 3) else 1
    else if sumOK r then 3 else 1
  else if sumOK r then 6 else 1

def row (r : Raw) : Row := ⟨code r, r.k == 1#8, r.c, r.w, r.n⟩

theorem guardedSub (r : Raw) : (r.s-r.c = r.w ∧ ¬r.s < r.c) ↔ conserved r := by
  have := r.s.isLt
  have := r.c.isLt
  have := r.w.isLt
  rw [BitVec.toNat_eq, BitVec.lt_def, BitVec.toNat_sub, conserved]
  omega

theorem guardedAdd (r : Raw) : sumOK r ↔ conserved r := by
  have := r.s.isLt
  have := r.c.isLt
  have := r.w.isLt
  rw [sumOK, BitVec.toNat_eq, BitVec.toNat_add, conserved]
  omega

theorem priority (r : Raw) :
    code r = if conserved r then
      if r.k = 0#8 then (if maintOK r then 0 else 2)
      else if r.k = 1#8 then (if r.w = 0#64 ∧ payOK r then 0 else 3)
      else 6
    else 1 := by
  simp only [code, guardedSub, guardedAdd]
  by_cases a : r.k = 0#8
  · simp [a]
  by_cases b : r.k = 1#8
  · by_cases w : r.w = 0#64
    · have eq : conserved r ↔ r.s = r.c := by simp [conserved, w, BitVec.toNat_inj]
      simp [b, w, eq]
    · simp [b, w]
  · simp [a, b]

def flagMask (r : Raw) : U8 :=
  let pay := r.k = 1#8
  (r.f &&& (if pay then 15#8 else 7#8)) ^^^ (if pay then 11#8 else 4#8)

def flagsMatch (f : U8) : Prop :=
  ((f &&& 7#8) = 4#8 ↔ maintBits f = true) ∧
  ((f &&& 15#8) = 11#8 ↔ payBits f = true)
instance (f : U8) : Decidable (flagsMatch f) := by unfold flagsMatch; infer_instance

/-- Exhaust all 256 byte values by kernel reduction, including high bits. -/
theorem flags (f : U8) : flagsMatch f := by
  have table : (List.range 256).all
      (fun n => decide (flagsMatch (BitVec.ofNat 8 n))) = true := by decide
  have hit := of_decide_eq_true (List.all_eq_true.mp table f.toNat
    (List.mem_range.mpr f.isLt))
  simpa using hit

def paymentMask (r : Raw) : U64 :=
  if 0#64 < r.n then BitVec.allOnes 64 else 0#64

def feeMask (r : Raw) : U64 :=
  ((r.s-r.c) ^^^ r.w) ||| (if r.s < r.c then BitVec.allOnes 64 else 0#64)

def mismatch (r : Raw) : U64 := (r.ac ^^^ r.n) ||| (r.af ^^^ r.c) ||| r.w

def bad (r : Raw) : U64 :=
  feeMask r ||| (paymentMask r &&& mismatch r) ||| (r.k.setWidth 64 + paymentMask r)

def clean (r : Raw) : Prop := bad r = 0#64 ∧ flagMask r = 0#8
instance (r : Raw) : Decidable (clean r) := by unfold clean; infer_instance

theorem feeTest (r : Raw) : feeMask r = 0#64 ↔ conserved r := by
  rw [feeMask, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ← guardedSub]
  by_cases b : r.s < r.c <;> simp [b]

theorem tagTest (k : U8) :
    (k.setWidth 64 = 0#64 ↔ k = 0#8) ∧
    (k.setWidth 64 + BitVec.allOnes 64 = 0#64 ↔ k = 1#8) := by
  have eq : k.setWidth 64 + BitVec.allOnes 64 = 0#64 ↔ k.setWidth 64 = 1#64 := by
    exact BitVec.add_left_inj (x := k.setWidth 64) (y := 1#64) (BitVec.allOnes 64)
  rw [eq]
  constructor <;>
    rw [BitVec.toNat_eq, BitVec.toNat_eq (x := k), BitVec.toNat_setWidth_of_le (by decide)] <;> rfl

theorem selected (r : Raw) :
    paymentMask r = if r.n = 0#64 then 0#64 else BitVec.allOnes 64 := by
  have nz : 0#64 < r.n ↔ r.n ≠ 0#64 := by
    simp only [BitVec.lt_def, ne_eq, BitVec.toNat_eq, BitVec.toNat_ofNat]
    omega
  simp [paymentMask, nz]

theorem amountTest (r : Raw) :
    bad r = 0#64 ↔ conserved r ∧
      ((r.k = 0#8 ∧ r.n = 0#64) ∨
       (r.k = 1#8 ∧ r.n ≠ 0#64 ∧ r.w = 0#64 ∧ r.ac = r.n ∧ r.af = r.c)) := by
  rw [bad, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, feeTest, selected]
  by_cases h : r.n = 0#64
  · simp [h, (tagTest r.k).1]
  · rw [if_neg h, BitVec.allOnes_and, (tagTest r.k).2]
    simp [h, mismatch, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff,
          and_assoc, and_comm]

theorem maskIff (r : Raw) : clean r ↔ code r = 0 := by
  rw [clean, amountTest, flagMask, BitVec.xor_eq_zero_iff, priority]
  have f := flags r.f
  by_cases v : conserved r
  · by_cases a : r.k = 0#8
    · simp [v, a, f.1, maintOK]
    by_cases b : r.k = 1#8
    · simp [v, b, f.2, payOK, and_assoc, and_left_comm, and_comm]
    · simp [v, a, b]
  · simp [v]

def sourceStep (t : Totals) (r : Raw) : Totals :=
  if r.k = 1#8 then
    {t with payments := t.payments+1, qualifying := t.qualifying+r.n.toNat,
            credited := t.credited+r.c.toNat}
  else
    {t with maintenance := t.maintenance+1, scheduled := t.scheduled+r.s.toNat,
            received := t.received+r.c.toNat, forgiven := t.forgiven+r.w.toNat}

theorem advanceRow (t : Totals) (r : Raw) (h : clean r) :
    advance t (row r) = sourceStep t r := by
  have eq := ((amountTest r).mp h.1).1
  unfold conserved at eq
  simp [advance, row, sourceStep, eq]

/-- A failed validation leaves every field untouched and retains the
source reason. On success the receipt-count check precedes wide credits. -/
theorem firstCode (t : Totals) (r : Raw) :
    scalar t [row r] =
      if code r ≠ 0 then ⟨t,0,code r⟩
      else if ¬ counts (sourceStep t r) then ⟨t,0,4⟩
      else if ¬ wide (sourceStep t r) then ⟨t,0,5⟩
      else ⟨sourceStep t r,1,0⟩ := by
  have c : (row r).code = code r := rfl
  by_cases ok : code r = 0
  · simp [scalar, c, ok, advanceRow t r ((maskIff r).mpr ok), offset]
  · simp [scalar, c, ok]

/-- Natural totals for the exact operands of the four lane sums and
the payment tag. Invalid rows may have arbitrary provisional sums. -/
def addLane (r : Raw) (s : Credits) : Credits :=
  let p := paymentMask r
  ⟨s.paid+r.k.toNat, s.mc+(r.c &&& (~~~p)).toNat, s.mw+r.w.toNat,
   s.total+r.n.toNat, s.pc+(r.c &&& p).toNat⟩

theorem tagBound (r : Raw) (h : clean r) : r.k.toNat ≤ 1 := by
  rcases ((amountTest r).mp h.1).2 with ⟨k,_⟩ | ⟨k,_⟩ <;> rw [k] <;> decide

theorem addExact (r : Raw) (h : clean r) (xs : List Row) :
    addLane r (collect xs) = collect (row r :: xs) := by
  rcases ((amountTest r).mp h.1).2 with ⟨k,n⟩ | ⟨k,n,w,_⟩
  · simp [addLane, selected, k, n, collect, row]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow r.c.isLt
  · simp [addLane, selected, k, n, w, collect, row]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow r.c.isLt

theorem validatedCredits (r : Raw) :
    clean r ↔ code r = 0 ∧ ∀ xs, addLane r (collect xs) = collect (row r :: xs) :=
  ⟨fun h => ⟨(maskIff r).mp h, addExact r h⟩, fun h => (maskIff r).mpr h.1⟩

def flagsOr (xs : List Raw) := xs.foldr (fun r acc => flagMask r ||| acc) 0#8
def wordsOr (xs : List Raw) := xs.foldr (fun r acc => bad r ||| acc) 0#64
def clear (xs : List Raw) := wordsOr xs = 0#64 ∧ flagsOr xs = 0#8

theorem clearCons (r : Raw) (rs : List Raw) :
    clear (r::rs) ↔ clean r ∧ clear rs := by
  simp only [clear, flagsOr, wordsOr, List.foldr_cons, BitVec.or_eq_zero_iff, clean]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩, fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem clearIff (xs : List Raw) :
    clear xs ↔ (xs.map row).all (fun x => x.code == 0) = true := by
  induction xs with
  | nil => exact iff_of_true ⟨rfl,rfl⟩ rfl
  | cons r rs ih =>
    rw [clearCons, maskIff, ih, List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq]
    rfl

def sums (xs : List Raw) : Credits := xs.foldr addLane ⟨0,0,0,0,0⟩

theorem sumsExact (xs : List Raw) (h : clear xs) :
    sums xs = collect (xs.map row) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨ok,rest⟩ := (clearCons r rs).mp h
    change addLane r (sums rs) = collect (row r :: rs.map row)
    rw [ih rest, addExact r ok]

def canCommit (t : Totals) (xs : List Raw) : Prop :=
  let s := sums xs
  clear xs ∧
  (t.maintenance + (256-s.paid) < 2^64 ∧ t.payments+s.paid < 2^64) ∧
  mergeOK t.scheduled (s.mc+s.mw) ∧ mergeOK t.received s.mc ∧
  mergeOK t.forgiven s.mw ∧ mergeOK t.qualifying s.total ∧ mergeOK t.credited s.pc

instance (t : Totals) (xs : List Raw) : Decidable (canCommit t xs) := by
  unfold canCommit clear mergeOK
  infer_instance

theorem checkEq (t : Totals) (xs : List Raw) :
    canCommit t xs ↔ checked t (xs.map row) := by
  unfold canCommit checked
  dsimp only
  rw [← clearIff]
  by_cases ok : clear xs
  · rw [sumsExact xs ok]
  · simp [ok]

theorem groupIff (t : Totals) (xs : List Raw) (ht : fits t) (n : xs.length = 256) :
    canCommit t xs ↔ (scalar t (xs.map row)).code = 0 :=
  (checkEq t xs).trans (acceptedIff t _ ht (by simpa using n))

def applySums (t : Totals) (s : Credits) : Totals :=
  ⟨t.maintenance+(256-s.paid), t.scheduled+(s.mc+s.mw), t.received+s.mc,
   t.forgiven+s.mw, t.payments+s.paid, t.qualifying+s.total, t.credited+s.pc⟩

def grouped (t : Totals) (tail : List Raw) : List (List Raw) → Result
  | [] => scalar t (tail.map row)
  | xs :: more =>
    if xs.length = 256 ∧ canCommit t xs then
      offset 256 (grouped (applySums t (sums xs)) tail more)
    else scalar t (((xs :: more).flatten ++ tail).map row)

theorem projected (t : Totals) (tail : List Raw) (groups : List (List Raw)) :
    grouped t tail groups = blocked t (tail.map row) (groups.map (List.map row)) := by
  induction groups generalizing t with
  | nil => rfl
  | cons xs more ih =>
    simp only [grouped, List.map_cons, blocked, List.length_map, ← checkEq]
    split
    · next h =>
      have eq : applySums t (sums xs) = post t (xs.map row) := by
        simp only [applySums, post, sumsExact xs h.2.1, List.length_map, h.1]
      rw [ih, eq]
    · simp only [List.map_append, List.map_flatten, List.map_cons]

theorem replay (t : Totals) (tail : List Raw) (groups : List (List Raw)) (ht : fits t) :
    grouped t tail groups = scalar t ((groups.flatten ++ tail).map row) := by
  rw [projected, BlockedTotals.replay _ _ _ ht, List.map_append, List.map_flatten]

#print axioms guardedSub
#print axioms guardedAdd
#print axioms priority
#print axioms flags
#print axioms feeTest
#print axioms tagTest
#print axioms selected
#print axioms amountTest
#print axioms maskIff
#print axioms advanceRow
#print axioms firstCode
#print axioms tagBound
#print axioms addExact
#print axioms validatedCredits
#print axioms clearCons
#print axioms clearIff
#print axioms sumsExact
#print axioms checkEq
#print axioms groupIff
#print axioms projected
#print axioms replay
end NiuePay.BlockedRow

