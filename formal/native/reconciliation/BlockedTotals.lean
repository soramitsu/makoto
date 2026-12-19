import Std

/-! Grouped reconciliation on validated rows. Row.code is the result of
source validation before checking any credit. For valid maintenance rows,
scheduled = collected + waived and count = 0. For valid payments waived
is zero. The row decoder, vector validation masks and mapping from column
loads to lanes are inputs to this arithmetic model. -/
namespace NiuePay.BlockedTotals
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

structure Row where
  code : Nat
  payment : Bool
  collected : BitVec 64
  waived : BitVec 64
  count : BitVec 64

structure Totals where
  maintenance : Nat
  scheduled : Nat
  received : Nat
  forgiven : Nat
  payments : Nat
  qualifying : Nat
  credited : Nat

structure Credits where
  paid : Nat
  mc : Nat
  mw : Nat
  total : Nat
  pc : Nat

/-- The group computes five sums. Only validated groups use them. -/
def collect : List Row → Credits
  | [] => ⟨0,0,0,0,0⟩
  | x :: xs =>
    let s := collect xs
    if x.payment then
      ⟨s.paid+1, s.mc, s.mw, s.total+x.count.toNat, s.pc+x.collected.toNat⟩
    else
      ⟨s.paid, s.mc+x.collected.toNat, s.mw+x.waived.toNat, s.total, s.pc⟩

def post (t : Totals) (xs : List Row) : Totals :=
  let s := collect xs
  ⟨t.maintenance + (xs.length - s.paid), t.scheduled + (s.mc + s.mw),
   t.received+s.mc, t.forgiven+s.mw, t.payments+s.paid,
   t.qualifying+s.total, t.credited+s.pc⟩

def advance (t : Totals) (x : Row) : Totals :=
  if x.payment then
    { t with payments := t.payments+1, qualifying := t.qualifying+x.count.toNat,
             credited := t.credited+x.collected.toNat }
  else
    { t with maintenance := t.maintenance+1,
             scheduled := t.scheduled+(x.collected.toNat+x.waived.toNat),
             received := t.received+x.collected.toNat, forgiven := t.forgiven+x.waived.toNat }

def counts (t : Totals) : Prop := t.maintenance < 2^64 ∧ t.payments < 2^64
def wide (t : Totals) : Prop :=
  t.scheduled < 2^128 ∧ t.received < 2^128 ∧ t.forgiven < 2^128 ∧
  t.qualifying < 2^128 ∧ t.credited < 2^128
def fits (t : Totals) : Prop := counts t ∧ wide t
instance (t : Totals) : Decidable (counts t) := by unfold counts; infer_instance
instance (t : Totals) : Decidable (wide t) := by unfold wide; infer_instance

def commit (t : Totals) (xs : List Row) : Prop :=
  xs.all (fun x => x.code == 0) = true ∧ fits (post t xs)

instance (t : Totals) (xs : List Row) : Decidable (commit t xs) := by
  unfold commit fits
  infer_instance

structure Result where
  totals : Totals
  accepted : Nat
  code : Nat

def offset (n : Nat) (out : Result) : Result := {out with accepted := n + out.accepted}

/-- Validate first, then check receipt count before wide credit.
None of the three refusal cases commits the failing row. -/
def scalar (t : Totals) : List Row → Result
  | [] => ⟨t,0,0⟩
  | x :: xs =>
    if x.code ≠ 0 then ⟨t,0,x.code⟩
    else if ¬ counts (advance t x) then ⟨t,0,4⟩
    else if ¬ wide (advance t x) then ⟨t,0,5⟩
    else offset 1 (scalar (advance t x) xs)

theorem paymentBound (xs : List Row) : (collect xs).paid ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [collect, List.length_cons]
    cases x.payment <;> simp <;> omega

theorem addRow (t : Totals) (x : Row) (xs : List Row) :
    post t (x::xs) = post (advance t x) xs := by
  have := paymentBound xs
  cases h : x.payment <;> simp [post, advance, collect, h, Totals.mk.injEq] <;> omega

private theorem postFits {t : Totals} {xs : List Row} (h : fits (post t xs)) : fits t := by
  simp only [fits, counts, wide, post] at h ⊢
  omega

private theorem commitCons (t : Totals) (x : Row) (xs : List Row) :
    commit t (x::xs) ↔ x.code = 0 ∧ fits (advance t x) ∧ commit (advance t x) xs := by
  simp only [commit, List.all_cons, Bool.and_eq_true, beq_iff_eq, addRow]
  exact ⟨fun ⟨⟨ok,rest⟩,fit⟩ => ⟨ok,postFits fit,rest,fit⟩,
         fun ⟨ok,_,rest,fit⟩ => ⟨⟨ok,rest⟩,fit⟩⟩

/-- Every credit is nonnegative, so the final bounds imply all prefix
bounds. An unsuccessful group must never bypass scalar error selection. -/
theorem commitIff (t : Totals) (xs : List Row) (ht : fits t) :
    commit t xs ↔ (scalar t xs).code = 0 := by
  induction xs generalizing t with
  | nil => simp [commit, post, collect, ht, scalar]
  | cons x xs ih =>
    rw [commitCons, scalar]
    by_cases ok : x.code = 0
    · by_cases c : counts (advance t x)
      · by_cases w : wide (advance t x)
        · rw [ih _ ⟨c,w⟩]
          simp [ok, fits, c, w, offset]
        · simp [ok, fits, c, w]
      · simp [ok, fits, c]
    · simp [ok]

theorem append (t : Totals) (xs tail : List Row) (ok : commit t xs) :
    scalar t (xs ++ tail) = offset xs.length (scalar (post t xs) tail) := by
  induction xs generalizing t with
  | nil => simp [post, collect, offset]
  | cons x xs ih =>
    obtain ⟨valid,⟨c,w⟩,rest⟩ := (commitCons _ _ _).mp ok
    rw [List.cons_append, scalar, addRow]
    simp [valid, c, w, ih _ rest, offset, Nat.add_assoc, Nat.add_left_comm]

theorem acceptedBound (t : Totals) (xs : List Row) :
    (scalar t xs).accepted ≤ xs.length := by
  induction xs generalizing t with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have bound := ih (advance t x)
    rw [scalar, List.length_cons]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    change 1 + (scalar (advance t x) xs).accepted ≤ xs.length + 1
    omega

theorem publishedIndex (t : Totals) (xs : List Row) (i : Nat) (h : i + xs.length ≤ 65535) :
    (BitVec.ofNat 64 (i + (scalar t xs).accepted)).toNat = i + (scalar t xs).accepted := by
  have := acceptedBound t xs
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

abbrev U64 := BitVec 64
abbrev U128 := BitVec 128

structure Lane where
  low : U64
  carry : U64

def accumulate (s : Lane) (x : U64) : Lane :=
  let next := s.low + x
  let mask := if next < x then BitVec.allOnes 64 else 0
  ⟨next, s.carry - mask⟩

def value (s : Lane) : Nat := s.carry.toNat * 2^64 + s.low.toNat

def mass {w : Nat} (xs : List (BitVec w)) := (xs.map BitVec.toNat).sum

/-- VCLT returns all ones on wrap. Subtracting the mask increments
the high word. Use the comparison against the new operand, as in C. -/
theorem carryStep (s : Lane) (x : U64) (h : s.carry.toNat < 128) :
    value (accumulate s x) = value s + x.toNat ∧
    (accumulate s x).carry.toNat ≤ s.carry.toNat + 1 := by
  have := x.isLt
  have := s.low.isLt
  simp only [value, accumulate, BitVec.lt_def, BitVec.toNat_add]
  have zero : (0 : BitVec 64).toNat = 0 := rfl
  split <;> simp only [BitVec.toNat_sub, BitVec.toNat_allOnes] <;> omega

theorem laneFold (s : Lane) (xs : List U64) (h : s.carry.toNat + xs.length ≤ 128) :
    value (xs.foldl accumulate s) = value s + mass xs ∧
    (xs.foldl accumulate s).carry.toNat ≤ s.carry.toNat + xs.length := by
  induction xs generalizing s with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [List.length_cons] at h
    obtain ⟨sum,bound⟩ := carryStep s x (by omega)
    obtain ⟨eq,le⟩ := ih (accumulate s x) (by omega)
    rw [List.foldl_cons]
    have e : mass (x::xs) = x.toNat + mass xs := by simp [mass]
    rw [e, List.length_cons]
    omega

def lane (xs : List U64) := xs.foldl accumulate ⟨0,0⟩

theorem laneExact (xs : List U64) (h : xs.length ≤ 128) :
    value (lane xs) = mass xs ∧ (lane xs).carry.toNat ≤ 128 := by
  obtain ⟨eq,le⟩ := laneFold ⟨0,0⟩ xs (by simpa using h)
  simp [value] at eq le
  unfold lane value
  exact ⟨eq,Nat.le_trans le h⟩

theorem massBound {w : Nat} (xs : List (BitVec w)) (n : Nat)
    (h : ∀ x ∈ xs, x.toNat ≤ n) : mass xs ≤ xs.length * n := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have small := h x (by simp)
    have bound := ih (fun y hy => h y (by simp [hy]))
    have e : mass (x::xs) = x.toNat + mass xs := by simp [mass]
    rw [e, List.length_cons, Nat.succ_mul]
    omega

def combine (a b : Lane) : U128 :=
  (BitVec.ofNat 128 (a.carry+b.carry).toNat <<< 64) +
    BitVec.ofNat 128 a.low.toNat + BitVec.ofNat 128 b.low.toNat

/-- VADDV first adds the two carry lanes at width 64. The shift
and both low additions are performed after widening to 128 bits. -/
theorem combineExact (xs ys : List U64) (hx : xs.length ≤ 128) (hy : ys.length ≤ 128) :
    (combine (lane xs) (lane ys)).toNat = mass xs + mass ys ∧
    mass xs + mass ys ≤ 256 * (2^64-1) := by
  obtain ⟨ax,bx⟩ := laneExact xs hx
  obtain ⟨ay,by'⟩ := laneExact ys hy
  have left := massBound xs (2^64-1) (fun x _ => by have := x.isLt; omega)
  have right := massBound ys (2^64-1) (fun x _ => by have := x.isLt; omega)
  have := (lane xs).low.isLt
  have := (lane ys).low.isLt
  unfold value at ax ay
  simp only [combine, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
             Nat.shiftLeft_eq]
  omega

/-- The scheduled delta is the sum of two independently reduced
maintenance lanes, even without using conservation to tighten the bound. -/
theorem scheduledExact (received forgiven : U128)
    (hr : received.toNat ≤ 256 * (2^64-1)) (hf : forgiven.toNat ≤ 256 * (2^64-1)) :
    (received+forgiven).toNat = received.toNat + forgiven.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem mergeExact (old delta : U128) :
    (old + delta ≥ old ↔ old.toNat + delta.toNat < 2^128) ∧
    (old + delta ≥ old → (old+delta).toNat = old.toNat + delta.toNat) := by
  have := old.isLt
  have := delta.isLt
  simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_add]
  omega

def byteLane (xs : List (BitVec 8)) : BitVec 8 := xs.foldl (· + ·) 0

private theorem byteFold (s : BitVec 8) (xs : List (BitVec 8))
    (h : s.toNat + mass xs < 256) :
    (xs.foldl (· + ·) s).toNat = s.toNat + mass xs := by
  induction xs generalizing s with
  | nil => simp [mass]
  | cons x xs ih =>
    have e : mass (x::xs) = x.toNat + mass xs := by simp [mass]
    rw [e] at h ⊢
    rw [List.foldl_cons, ih (s+x) (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add]
    omega

theorem byteExact (xs : List (BitVec 8)) (h : xs.length ≤ 32)
    (valid : ∀ x ∈ xs, x.toNat ≤ 1) :
    (byteLane xs).toNat = mass xs ∧ mass xs ≤ 32 := by
  have := massBound xs 1 valid
  have bound : mass xs ≤ 32 := by omega
  have sum := byteFold 0 xs (by simp; omega)
  exact ⟨by simpa [byteLane] using sum, bound⟩

def paid (lanes : List (List (BitVec 8))) : BitVec 16 :=
  BitVec.ofNat 16 (mass (lanes.map byteLane))

private theorem paymentLanes (lanes : List (List (BitVec 8)))
    (valid : ∀ xs ∈ lanes, xs.length ≤ 32 ∧ ∀ x ∈ xs, x.toNat ≤ 1) :
    mass (lanes.map byteLane) = mass lanes.flatten ∧ mass lanes.flatten ≤ lanes.length * 32 := by
  induction lanes with
  | nil => simp [mass]
  | cons xs more ih =>
    obtain ⟨size,bits⟩ := valid xs (by simp)
    obtain ⟨exactLane,bound⟩ := byteExact xs size bits
    obtain ⟨eq,le⟩ := ih (fun ys hy => valid ys (by simp [hy]))
    unfold mass at *
    rw [List.map_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
        List.sum_append, List.length_cons, Nat.succ_mul]
    omega

/-- VADDLV widens before summation, allowing all 256 payments. -/
theorem paidExact (lanes : List (List (BitVec 8))) (size : lanes.length = 8)
    (valid : ∀ xs ∈ lanes, xs.length ≤ 32 ∧ ∀ x ∈ xs, x.toNat ≤ 1) :
    (paid lanes).toNat = mass lanes.flatten ∧ mass lanes.flatten ≤ 256 := by
  obtain ⟨eq,le⟩ := paymentLanes lanes valid
  rw [paid, BitVec.toNat_ofNat, eq, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

/-- Even if every contributing amount is at the field maximum, the
four provisional vector sums and the derived scheduled credit fit. -/
private theorem provisional (xs : List Row) :
    let s := collect xs
    let limit := xs.length * (2^64-1)
    s.mc ≤ limit ∧ s.mw ≤ limit ∧ s.total ≤ limit ∧ s.pc ≤ limit := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    obtain ⟨mc, mw, total, pc⟩ := ih
    have small (v : U64) : v.toNat ≤ 2^64-1 := by have := v.isLt; omega
    have widen {a b : Nat} (le : a ≤ b) : a ≤ b + (2^64-1) :=
      Nat.le_trans le (Nat.le_add_right b _)
    cases h : x.payment <;> simp [collect, h, Nat.succ_mul]
    · exact ⟨Nat.add_le_add mc (small _), Nat.add_le_add mw (small _),
        widen total, widen pc⟩
    · exact ⟨widen mc, widen mw, Nat.add_le_add total (small _), Nat.add_le_add pc (small _)⟩

def mergeOK (old delta : Nat) : Prop :=
  BitVec.ofNat 128 old + BitVec.ofNat 128 delta ≥ BitVec.ofNat 128 old

private theorem mergeGuard {old delta : Nat} (a : old < 2^128) (b : delta < 2^128) :
    mergeOK old delta ↔ old + delta < 2^128 := by
  unfold mergeOK
  rw [(mergeExact _ _).1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]

/-- A uint64 add overflow check succeeds exactly when the mathematical
sum fits. The five wide comparisons use wrapped 128-bit arithmetic. -/
def checked (t : Totals) (xs : List Row) : Prop :=
  let s := collect xs
  xs.all (fun x => x.code == 0) = true ∧
  (t.maintenance + (256-s.paid) < 2^64 ∧ t.payments+s.paid < 2^64) ∧
  mergeOK t.scheduled (s.mc+s.mw) ∧ mergeOK t.received s.mc ∧
  mergeOK t.forgiven s.mw ∧ mergeOK t.qualifying s.total ∧ mergeOK t.credited s.pc

instance (t : Totals) (xs : List Row) : Decidable (checked t xs) := by
  unfold checked mergeOK
  infer_instance

theorem checkedIff (t : Totals) (xs : List Row) (ht : fits t) (n : xs.length = 256) :
    checked t xs ↔ commit t xs := by
  have limits := provisional xs
  obtain ⟨scheduled, received, forgiven, qualifying, credited⟩ := ht.2
  unfold checked
  dsimp only
  rw [mergeGuard scheduled (by omega), mergeGuard received (by omega),
      mergeGuard forgiven (by omega), mergeGuard qualifying (by omega),
      mergeGuard credited (by omega)]
  simp only [commit, fits, counts, wide, post, n]

theorem acceptedIff (t : Totals) (xs : List Row) (ht : fits t) (n : xs.length = 256) :
    checked t xs ↔ (scalar t xs).code = 0 :=
  (checkedIff t xs ht n).trans (commitIff t xs ht)

/-- A failed credit or validation abandons every provisional field and
runs the scalar routine on the entire remaining suffix, including the
failed group. Successful groups shift the subsequent acceptance index. -/
def blocked (t : Totals) (tail : List Row) : List (List Row) → Result
  | [] => scalar t tail
  | xs :: more =>
    if xs.length = 256 ∧ checked t xs then
      offset 256 (blocked (post t xs) tail more)
    else scalar t ((xs :: more).flatten ++ tail)

theorem replay (t : Totals) (tail : List Row) (groups : List (List Row)) (ht : fits t) :
    blocked t tail groups = scalar t (groups.flatten ++ tail) := by
  induction groups generalizing t with
  | nil => rfl
  | cons xs more ih =>
    rw [blocked]
    split
    · next h =>
      have ok := (checkedIff t xs ht h.1).mp h.2
      rw [List.flatten_cons, List.append_assoc, append t xs _ ok, ih _ ok.2, h.1]
    · rfl

#print axioms paymentBound
#print axioms addRow
#print axioms commitIff
#print axioms append
#print axioms acceptedBound
#print axioms publishedIndex
#print axioms carryStep
#print axioms laneFold
#print axioms laneExact
#print axioms massBound
#print axioms combineExact
#print axioms scheduledExact
#print axioms mergeExact
#print axioms byteExact
#print axioms paidExact
#print axioms checkedIff
#print axioms acceptedIff
#print axioms replay
end NiuePay.BlockedTotals

