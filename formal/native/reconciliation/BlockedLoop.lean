import BlockedRow

/-! One vector iteration consumes eight adjacent rows. Each byte lane
gets one update, and each word lane gets four. Model registers by their
independent lane folds, using the all-zero condition on the final masks.
Loads and machine lane selection are outside this arithmetic proof. -/
namespace NiuePay.BlockedLoop
open BlockedTotals BlockedRow
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev Octet := Fin 8 → Raw
def slots : List (Fin 8) := [0,1,2,3,4,5,6,7]
def ordered (x : Octet) := slots.map x
def rows (xs : List Octet) := xs.flatMap ordered
def part (odd : Bool) (x : Octet) : List Raw :=
  if odd then [x 1, x 3, x 5, x 7] else [x 0, x 2, x 4, x 6]

theorem rowCount (xs : List Octet) : (rows xs).length = xs.length * 8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rows, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    change 8 + (rows xs).length = _
    rw [ih, Nat.add_comm]

theorem pairCount (xs : List Octet) (odd : Bool) :
    (xs.flatMap (part odd)).length = xs.length * 4 := by
  have len (x : Octet) : (part odd x).length = 4 := by cases odd <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, len, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]

theorem cover (x : Octet) (r : Raw) :
    r ∈ ordered x ↔ r ∈ part false x ∨ r ∈ part true x := by
  simp [ordered, slots, part, or_assoc, or_left_comm, or_comm]

def flagsLane (xs : List Octet) (i : Fin 8) : U8 :=
  xs.foldl (fun f x => f ||| flagMask (x i)) 0

def wordsLane (xs : List Octet) (odd : Bool) : U64 :=
  xs.foldl (fun w x => (part odd x).foldl (fun a r => a ||| bad r) w) 0

def masks (xs : List Octet) : Prop :=
  (∀ i ∈ slots, flagsLane xs i = 0#8) ∧ wordsLane xs false = 0#64 ∧ wordsLane xs true = 0#64

instance (xs : List Octet) : Decidable (masks xs) := by unfold masks; infer_instance

theorem orFold {α : Type} {w : Nat} (xs : List α) (f : α → BitVec w) (a : BitVec w) :
    xs.foldl (fun b x => b ||| f x) a = 0#w ↔ a = 0#w ∧ ∀ x ∈ xs, f x = 0#w := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, BitVec.or_eq_zero_iff, List.forall_mem_cons, and_assoc]

private theorem clearAt (rs : List Raw) : clear rs ↔ ∀ r ∈ rs, clean r := by
  induction rs with
  | nil => exact iff_of_true ⟨rfl,rfl⟩ (by simp)
  | cons r rs ih => rw [clearCons, ih, List.forall_mem_cons]

theorem masksIff (xs : List Octet) : masks xs ↔ clear (rows xs) := by
  have flag (i : Fin 8) : flagsLane xs i = 0#8 ↔ ∀ x ∈ xs, flagMask (x i) = 0#8 := by
    exact (orFold xs (fun x => flagMask (x i)) 0#8).trans (and_iff_right rfl)
  have word (odd : Bool) :
      wordsLane xs odd = 0#64 ↔ ∀ r ∈ xs.flatMap (part odd), bad r = 0#64 := by
    rw [wordsLane, ← List.foldl_flatMap]
    exact (orFold _ bad 0#64).trans (and_iff_right rfl)
  simp only [masks, flag, word, clearAt]
  constructor
  · rintro ⟨f,e,o⟩ r hr
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hr
    constructor
    · rcases (cover x r).mp mem with h | h
      · exact e r (List.mem_flatMap.mpr ⟨x,hx,h⟩)
      · exact o r (List.mem_flatMap.mpr ⟨x,hx,h⟩)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      exact f i hi x hx
  · intro h
    refine ⟨fun i hi x hx => ?_,fun r hr => ?_,fun r hr => ?_⟩
    · exact (h (x i) (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨i,hi,rfl⟩⟩)).2
    · obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hr
      exact (h r (List.mem_flatMap.mpr ⟨x,hx,(cover x r).mpr (.inl mem)⟩)).1
    · obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hr
      exact (h r (List.mem_flatMap.mpr ⟨x,hx,(cover x r).mpr (.inr mem)⟩)).1

def tagsLane (xs : List Octet) (i : Fin 8) : U8 :=
  xs.foldl (fun p x => p + (x i).k) 0

def tagStreams (xs : List Octet) := slots.map (fun i => xs.map (fun x => (x i).k))
def payments (xs : List Octet) := BitVec.ofNat 16 (mass (slots.map (tagsLane xs)))

theorem tagMass (xs : List Octet) :
    mass (tagStreams xs).flatten = mass ((rows xs).map Raw.k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [mass, tagStreams, rows, ordered, slots, Function.comp_def] at ih ⊢
    omega

theorem paymentsExact (xs : List Octet) (size : xs.length = 32) (h : masks xs) :
    (payments xs).toNat = mass ((rows xs).map Raw.k) ∧ (payments xs).toNat ≤ 256 := by
  have bound : ∀ ys ∈ tagStreams xs, ys.length ≤ 32 ∧ ∀ x ∈ ys, x.toNat ≤ 1 := by
    intro ys hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [size], ?_⟩
    intro y mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact tagBound _ ((clearAt _).mp ((masksIff xs).mp h) _
      (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨i,hi,rfl⟩⟩))
  have eq : payments xs = paid (tagStreams xs) := by
    simp [payments, paid, tagStreams, byteLane, List.foldl_map, Function.comp_def]
    rfl
  obtain ⟨v,b⟩ := paidExact (tagStreams xs) (by rw [tagStreams, List.length_map]; rfl) bound
  rw [eq, v]
  exact ⟨tagMass xs,b⟩

def pairLane (xs : List Octet) (odd : Bool) (f : Raw → U64) : Lane :=
  xs.foldl (fun s x => (part odd x).foldl (fun a r => accumulate a (f r)) s) ⟨0,0⟩

def amount (xs : List Octet) (f : Raw → U64) : U128 :=
  combine (pairLane xs false f) (pairLane xs true f)

theorem pairFold (xs : List Octet) (odd : Bool) (f : Raw → U64) :
    pairLane xs odd f = lane ((xs.flatMap (part odd)).map f) := by
  rw [lane, List.foldl_map, List.foldl_flatMap]
  rfl

theorem boundedCarry (xs : List Octet) (size : xs.length ≤ 32) (odd : Bool) (f : Raw → U64) :
    (pairLane xs odd f).carry.toNat ≤ 128 := by
  rw [pairFold]
  exact (laneExact _ (by rw [List.length_map, pairCount]; omega)).2

theorem pairMass (xs : List Octet) (f : Raw → U64) :
    mass ((xs.flatMap (part false)).map f) + mass ((xs.flatMap (part true)).map f) =
    mass ((rows xs).map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [mass, rows, part, ordered, slots, Function.comp_def] at ih ⊢
    omega

theorem amountExact (xs : List Octet) (size : xs.length = 32) (f : Raw → U64) :
    (amount xs f).toNat = mass ((rows xs).map f) ∧
    (amount xs f).toNat ≤ 256 * (2^64-1) := by
  have n (odd : Bool) : ((xs.flatMap (part odd)).map f).length ≤ 128 := by
    rw [List.length_map, pairCount, size]
    decide
  obtain ⟨v,b⟩ := combineExact _ _ (n false) (n true)
  rw [amount, pairFold, pairFold, v]
  exact ⟨pairMass xs f,b⟩

def maintenance (r : Raw) := r.c &&& (~~~(paymentMask r))
def payment (r : Raw) := r.c &&& paymentMask r

def reduced (xs : List Octet) : Credits :=
  ⟨(payments xs).toNat, (amount xs maintenance).toNat, (amount xs Raw.w).toNat,
   (amount xs Raw.n).toNat, (amount xs payment).toNat⟩

def scheduled (xs : List Octet) := amount xs maintenance + amount xs Raw.w

theorem creditMass (rs : List Raw) :
    sums rs = ⟨mass (rs.map Raw.k), mass (rs.map maintenance), mass (rs.map Raw.w),
               mass (rs.map Raw.n), mass (rs.map payment)⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change addLane r (sums rs) = _
    rw [ih]
    simp [addLane, maintenance, payment, mass, Nat.add_comm]

theorem reducedExact (xs : List Octet) (size : xs.length = 32) (h : masks xs) :
    reduced xs = sums (rows xs) := by
  rw [reduced, creditMass, (paymentsExact xs size h).1, (amountExact xs size maintenance).1,
      (amountExact xs size Raw.w).1, (amountExact xs size Raw.n).1,
      (amountExact xs size payment).1]

theorem scheduleExact (xs : List Octet) (size : xs.length = 32) :
    (scheduled xs).toNat = (reduced xs).mc + (reduced xs).mw :=
  scheduledExact _ _ (amountExact xs size maintenance).2 (amountExact xs size Raw.w).2

/-- After the mask check, the widened tag count is at most 256. Hence
GROUP - paid agrees with natural subtraction, including all payments. -/
def remaining (xs : List Octet) := (256#64 - (payments xs).setWidth 64).toNat

theorem remainingExact (xs : List Octet) (size : xs.length = 32) (h : masks xs) :
    remaining xs = 256 - (reduced xs).paid := by
  have := (paymentsExact xs size h).2
  simp only [remaining, BitVec.toNat_sub, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64),
             reduced, BitVec.toNat_ofNat]
  omega

def safe (t : Totals) (xs : List Octet) : Prop :=
  let s := reduced xs
  masks xs ∧
  (t.maintenance + remaining xs < 2^64 ∧ t.payments+s.paid < 2^64) ∧
  mergeOK t.scheduled (scheduled xs).toNat ∧ mergeOK t.received s.mc ∧
  mergeOK t.forgiven s.mw ∧ mergeOK t.qualifying s.total ∧ mergeOK t.credited s.pc

instance (t : Totals) (xs : List Octet) : Decidable (safe t xs) := by
  unfold safe mergeOK
  infer_instance

theorem safeIff (t : Totals) (xs : List Octet) (size : xs.length = 32) :
    safe t xs ↔ canCommit t (rows xs) := by
  unfold safe canCommit
  dsimp only
  rw [← masksIff]
  by_cases h : masks xs
  · rw [remainingExact xs size h, scheduleExact xs size, reducedExact xs size h]
  · simp [h]

theorem fullGroup (t : Totals) (xs : List Octet) (size : xs.length = 32) (ht : fits t) :
    safe t xs ↔ (scalar t ((rows xs).map row)).code = 0 :=
  (safeIff t xs size).trans (groupIff t _ ht (by rw [rowCount, size]))

def store (w a b : Nat) := (BitVec.ofNat w a + BitVec.ofNat w b).toNat

theorem storeExact (w a b : Nat) (h : a+b < 2^w) : store w a b = a+b := by
  rw [store, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2^w by omega), Nat.mod_eq_of_lt (show b < 2^w by omega),
      Nat.mod_eq_of_lt h]

def next (t : Totals) (xs : List Octet) : Totals :=
  let s := reduced xs
  ⟨store 64 t.maintenance (remaining xs), store 128 t.scheduled (scheduled xs).toNat,
   store 128 t.received s.mc, store 128 t.forgiven s.mw, store 64 t.payments s.paid,
   store 128 t.qualifying s.total, store 128 t.credited s.pc⟩

/-- All seven machine fields after a successful group. No assumptions
about which accepted rows are maintenance or payment are needed. -/
theorem nextExact (t : Totals) (xs : List Octet) (size : xs.length = 32)
    (ht : fits t) (ok : safe t xs) :
    next t xs = applySums t (sums (rows xs)) ∧ fits (next t xs) := by
  have n : ((rows xs).map row).length = 256 := by rw [List.length_map, rowCount, size]
  have postOK := ((checkedIff t _ ht n).mp
    ((checkEq t _).mp ((safeIff t xs size).mp ok))).2
  have eq : post t ((rows xs).map row) = applySums t (sums (rows xs)) := by
    rw [post, n, applySums, sumsExact _ ((masksIff xs).mp ok.1)]
  rw [eq] at postOK
  suffices e : next t xs = applySums t (sums (rows xs)) from
    ⟨e, by rw [e]; exact postOK⟩
  obtain ⟨⟨a,b⟩,c,d,e,f,g⟩ := postOK
  unfold next
  dsimp only
  rw [remainingExact xs size ok.1, scheduleExact xs size, reducedExact xs size ok.1]
  let s := sums (rows xs)
  rw [storeExact 64 t.maintenance (256-s.paid) a, storeExact 64 t.payments s.paid b,
      storeExact 128 t.scheduled (s.mc+s.mw) c, storeExact 128 t.received s.mc d,
      storeExact 128 t.forgiven s.mw e, storeExact 128 t.qualifying s.total f,
      storeExact 128 t.credited s.pc g]
  rfl

def run (t : Totals) (tail : List Raw) : List (List Octet) → Result
  | [] => scalar t (tail.map row)
  | xs :: more =>
    if xs.length = 32 ∧ safe t xs then
      offset 256 (run (next t xs) tail more)
    else scalar t ((((xs :: more).map rows).flatten ++ tail).map row)

theorem project (t : Totals) (tail : List Raw) (groups : List (List Octet)) (ht : fits t) :
    run t tail groups = grouped t tail (groups.map rows) := by
  induction groups generalizing t with
  | nil => rfl
  | cons xs more ih =>
    have h : (rows xs).length = 256 ∧ canCommit t (rows xs) ↔ xs.length = 32 ∧ safe t xs := by
      rw [rowCount]
      by_cases len : xs.length = 32
      · rw [safeIff t xs len]
        simp [len]
      · have ne : xs.length * 8 ≠ 256 := by omega
        simp [ne, len]
    simp only [run, List.map_cons, grouped, h]
    split
    · next valid =>
      obtain ⟨eq,fit⟩ := nextExact t xs valid.1 ht valid.2
      rw [ih _ fit, eq]
    · rfl

theorem replay (t : Totals) (tail : List Raw) (groups : List (List Octet)) (ht : fits t) :
    run t tail groups = scalar t (((groups.map rows).flatten ++ tail).map row) := by
  rw [project t tail groups ht, BlockedRow.replay _ _ _ ht]

#print axioms rowCount
#print axioms pairCount
#print axioms cover
#print axioms orFold
#print axioms masksIff
#print axioms tagMass
#print axioms paymentsExact
#print axioms pairFold
#print axioms boundedCarry
#print axioms pairMass
#print axioms amountExact
#print axioms creditMass
#print axioms reducedExact
#print axioms scheduleExact
#print axioms remainingExact
#print axioms safeIff
#print axioms fullGroup
#print axioms storeExact
#print axioms nextExact
#print axioms project
#print axioms replay
end NiuePay.BlockedLoop
