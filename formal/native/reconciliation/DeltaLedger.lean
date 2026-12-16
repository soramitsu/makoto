import Headroom
import Totals

/-!
Independent semantic model of deferred maintenance updates. The proof starts
from a batch shape and arbitrary opening totals. It checks the two-limb
arithmetic, accepted prefix, status and publication against the original row
rule. It makes no claim about translation to Core or machine instructions.
-/

namespace NiuePay.Batch.DeltaLedger
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev Wide := Word × Word

private theorem etaPair (x : Wide) : (x.1, x.2) = x := rfl

def value (x : Wide) := wide x.1 x.2

def credit (x : Wide) (v : Word) : Wide := (roomUpper x.1 x.2 v, x.2 + v)

def merge (x d : Wide) : Wide :=
  let low := credit x d.2
  (low.1 + d.1, low.2)

theorem creditExact (x : Wide) (v : Word) (h : x.1.toNat < top.toNat) :
    value (credit x v) = value x + v.toNat ∧
    (credit x v).1.toNat ≤ x.1.toNat + 1 := by
  change x.1.toNat < 18446744073709551615 at h
  simp only [credit, value, wide, roomUpper_eq, upper, BitVec.toNat_add]
  split
  · rename_i small
    rw [Nat.mod_eq_of_lt small]
    omega
  · rename_i big
    have := x.2.isLt
    have := v.isLt
    simp only [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (show x.1.toNat + 1 < 2^64 by omega),
        Nat.mod_eq_sub_mod (Nat.le_of_not_gt big), Nat.mod_eq_of_lt (show x.2.toNat + v.toNat - 2^64 < 2^64 by omega)]
    omega

/-- The first carry is included before adding the other high word. -/
theorem mergeExact (x d : Wide) (h : x.1.toNat + d.1.toNat < top.toNat) :
    value (merge x d) = value x + value d ∧
    (merge x d).1.toNat ≤ x.1.toNat + d.1.toNat + 1 := by
  obtain ⟨eq, bound⟩ := creditExact x d.2 (by omega)
  change x.1.toNat + d.1.toNat < 18446744073709551615 at h
  have ok : (credit x d.2).1.toNat + d.1.toNat < 2^64 := by omega
  simp only [merge, value, wide, BitVec.toNat_add, Nat.mod_eq_of_lt ok] at eq ⊢
  omega

def limit : Word := 18446744073709420543

def guardOK (s : Totals) (n : Word) : Prop :=
  s.m ≤ top - n ∧ s.sh ≤ limit ∧ s.ch ≤ limit ∧ s.wh ≤ limit ∧
  s.p ≤ top - n ∧ s.qh ≤ top - n ∧ s.ph ≤ top - n

instance (s n) : Decidable (guardOK s n) := by unfold guardOK; infer_instance

variable {s u : Totals} {n : Word} {rows : List Row} {out : Outcome Totals}

theorem capacity (ok : guardOK s n) (small : n.toNat ≤ 65535) : Headroom s n.toNat := by
  obtain ⟨m, sh, ch, wh, p, qh, ph⟩ := ok
  have reserve : limit ≤ top - n := by
    have le : n ≤ top := BitVec.le_def.mpr (Nat.le_of_lt_succ n.isLt)
    rw [BitVec.le_def, BitVec.toNat_sub_of_le le]
    change 18446744073709420543 ≤ 18446744073709551615 - n.toNat
    omega
  exact (hasRoom_iff _ _).mp ⟨m, BitVec.le_trans sh reserve, BitVec.le_trans ch reserve,
    BitVec.le_trans wh reserve, p, qh, ph⟩

/-- The live maintenance fields track increments only. The payment fields
are running totals. The other fields are left at their entry values. -/
def initial (s : Totals) : Totals :=
  { s with ch := 0, cl := 0, wh := 0, wl := 0 }

def collected (d : Totals) : Wide := (d.ch, d.cl)
def waived (d : Totals) : Wide := (d.wh, d.wl)
def scheduled (d : Totals) : Wide := (d.sh, d.sl)

def advance (d : Totals) (r : Row) : Totals :=
  if r.k = 0 then
    let c := credit (collected d) r.c
    let w := credit (waived d) r.w
    { d with ch := c.1, cl := c.2, wh := w.1, wl := w.2 }
  else payment d r

def publish (s d : Totals) (i : Word) : Totals :=
  let delta := merge (collected d) (waived d)
  let a := merge (scheduled d) delta
  let c := merge (collected s) (collected d)
  let w := merge (waived s) (waived d)
  { d with m := d.m + (i - (d.p - s.p)), sh := a.1, sl := a.2,
           ch := c.1, cl := c.2, wh := w.1, wl := w.2 }

/-- Numerical meaning at every visited prefix, relative to the checked
accumulator u. Conservation uses the two deltas rather than the opening
values, which may already be out of balance. -/
structure Live (s d u : Totals) (i : Nat) : Prop where
  frozen : d.m = s.m ∧ scheduled d = scheduled s
  payments : d.p = u.p ∧ d.qh = u.qh ∧ d.ql = u.ql ∧ d.ph = u.ph ∧ d.pl = u.pl
  counts : s.p.toNat ≤ d.p.toNat ∧ d.p.toNat ≤ s.p.toNat + i ∧
           u.m.toNat + d.p.toNat = s.m.toNat + s.p.toNat + i
  bounds : d.ch.toNat ≤ i ∧ d.wh.toNat ≤ i
  creditC : value (collected u) = value (collected s) + value (collected d)
  creditW : value (waived u) = value (waived s) + value (waived d)
  debit : value (scheduled u) =
    value (scheduled s) + (value (collected d) + value (waived d))

theorem empty (s : Totals) : Live s (initial s) s 0 := by
  constructor <;> simp [initial, value, collected, waived, scheduled, wide]

variable {d v : Totals} {i rest : Nat} {r : Row}

private theorem bump {x : Word} (h : x.toNat + (rest+1) ≤ top.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  change x.toNat + (rest + 1) ≤ 18446744073709551615 at h
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem committed (ok : step u r = (v, 0)) :
    (r.k = 0 ∧ r.c.toNat + r.w.toNat = r.s.toNat ∧ v = maintenance u r) ∨
    (r.k ≠ 0 ∧ v = payment u r) := by
  unfold step at ok
  split at ok
  case isFalse => cases ok
  rename_i amounts
  have eq : r.c.toNat + r.w.toNat = r.s.toNat := by
    rw [← amounts.2, BitVec.toNat_add, Nat.add_comm r.w.toNat, Nat.mod_eq_of_lt amounts.1]
  split at ok
  · rename_i h
    repeat' split at ok
    all_goals cases ok
    exact .inl ⟨h, eq, rfl⟩
  · rename_i h
    repeat' split at ok
    all_goals cases ok
    exact .inr ⟨h, rfl⟩

private theorem increased (x : Wide) (amount : Word) (ok : x.1.toNat < top.toNat) :
    value (upper x.1 x.2 amount, amount + x.2) = value x + amount.toNat := by
  simpa only [credit, roomUpper_eq, BitVec.add_comm] using (creditExact x amount ok).1

theorem Live.next (h : Live s d u i) (lt : i < 65535)
    (space : Headroom u (rest + 1)) (ok : step u r = (v, 0)) :
    Live s (advance d r) v (i + 1) := by
  obtain ⟨m, sh, ch, wh, p, _, _⟩ := space
  obtain ⟨frozen, same, counts, bounds, c, w, a⟩ := h
  rcases committed ok with ⟨kind, eq, rfl⟩ | ⟨kind, rfl⟩
  · have dc : (collected d).1.toNat < top.toNat := by
      change d.ch.toNat < 18446744073709551615
      omega
    have dw : (waived d).1.toNat < top.toNat := by
      change d.wh.toNat < 18446744073709551615
      omega
    obtain ⟨incC, boundC⟩ := creditExact _ r.c dc
    obtain ⟨incW, boundW⟩ := creditExact _ r.w dw
    have sumC := increased (collected u) r.c (by change u.ch.toNat < _; omega)
    have sumW := increased (waived u) r.w (by change u.wh.toNat < _; omega)
    have sumS := increased (scheduled u) r.s (by change u.sh.toNat < _; omega)
    simp only [collected, waived, scheduled] at sumC sumW sumS incC incW boundC boundW c w a
    constructor
    · exact by simpa only [advance, if_pos kind, scheduled] using frozen
    · exact by simpa only [advance, if_pos kind, maintenance] using same
    · simp only [advance, if_pos kind, maintenance, bump m]
      omega
    · simp only [advance, if_pos kind, collected, waived]
      omega
    · simp only [advance, if_pos kind, collected, maintenance, etaPair]
      omega
    · simp only [advance, if_pos kind, waived, maintenance, etaPair]
      omega
    · simp only [advance, if_pos kind, scheduled, collected, waived, maintenance, etaPair]
      omega
  · simp only [advance, if_neg kind]
    constructor
    · exact frozen
    · simp only [payment, same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2, and_self]
    · have q : d.p.toNat + (rest + 1) ≤ top.toNat := same.1.symm ▸ p
      simp only [payment, bump q]
      omega
    · simp only [payment]
      omega
    · exact c
    · exact w
    · exact a


private theorem eqWide {x y : Wide} (eq : value x = value y) : x = y := by
  have := x.2.isLt
  have := y.2.isLt
  unfold value wide at eq
  apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;> omega

/-- A published count has two subtractions. Neither subtraction borrows,
and the final addition cannot overflow, including at a refusal. -/
theorem Live.receipts {j : Word} (h : Live s d u j.toNat) :
    s.p ≤ d.p ∧ d.p - s.p ≤ j ∧
    s.m.toNat + (j - (d.p - s.p)).toNat = u.m.toNat ∧
    d.m + (j - (d.p - s.p)) = u.m := by
  obtain ⟨le, hi, eq⟩ := h.counts
  have paid := BitVec.le_def.mpr le
  have used : d.p - s.p ≤ j := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le paid]
    omega
  have current : s.m.toNat + (j - (d.p - s.p)).toNat = u.m.toNat := by
    rw [BitVec.toNat_sub_of_le used, BitVec.toNat_sub_of_le paid]
    omega
  refine ⟨paid, used, current, BitVec.eq_of_toNat_eq ?_⟩
  rw [h.frozen.1, BitVec.toNat_add, current, Nat.mod_eq_of_lt u.m.isLt]

/-- The two delta high words are each at most 65535. Their first
merge costs at most one extra unit, and the scheduled merge at most
one further unit. The fixed entry reserve is 2 * 65535 + 2. -/
theorem Live.amounts (h : Live s d u i) (ok : guardOK s n) (bound : i ≤ 65535) :
    merge (collected s) (collected d) = collected u ∧
    merge (waived s) (waived d) = waived u ∧
    merge (scheduled d) (merge (collected d) (waived d)) = scheduled u := by
  obtain ⟨_, sh, ch, wh, _⟩ := ok
  simp only [BitVec.le_def, show limit.toNat = 18446744073709420543 from rfl] at sh ch wh
  obtain ⟨hc, hw⟩ := h.bounds
  have ct : (collected s).1.toNat + (collected d).1.toNat < top.toNat := by
    change s.ch.toNat + d.ch.toNat < 18446744073709551615
    omega
  have wt : (waived s).1.toNat + (waived d).1.toNat < top.toNat := by
    change s.wh.toNat + d.wh.toNat < 18446744073709551615
    omega
  have dt : (collected d).1.toNat + (waived d).1.toNat < top.toNat := by
    change d.ch.toNat + d.wh.toNat < 18446744073709551615
    omega
  obtain ⟨eq, hi⟩ := mergeExact _ _ dt
  have st : (scheduled s).1.toNat + (merge (collected d) (waived d)).1.toNat < top.toNat := by
    change d.ch.toNat + d.wh.toNat + 1 ≥ _ at hi
    change s.sh.toNat + _ < 18446744073709551615
    omega
  refine ⟨eqWide ((mergeExact _ _ ct).1.trans h.creditC.symm),
          eqWide ((mergeExact _ _ wt).1.trans h.creditW.symm), eqWide ?_⟩
  rw [h.frozen.2, (mergeExact _ _ st).1, eq, h.debit]

theorem Live.restore {j : Word} (h : Live s d u j.toNat)
    (ok : guardOK s n) (bound : j.toNat ≤ 65535) :
    publish s d j = u := by
  obtain ⟨c, w, a⟩ := h.amounts ok bound
  have m := h.receipts.2.2.2
  obtain ⟨p, qh, ql, ph, pl⟩ := h.payments
  rw [p] at m
  simp only [publish, a, w, c, m, p, qh, ql, ph, pl]
  rfl


/-- Validation uses the payment shortcut first and guarded subtraction
for maintenance. It does not inspect the running totals. -/
def code (r : Row) : Nat :=
  if r.k = 1 then
    if r.w ≠ 0 then
      if r.c ≤ top - r.w ∧ r.c + r.w = r.s then 3 else 1
    else if r.s ≠ r.c then 1
    else if paymentFlags r.f ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c then 0 else 3
  else if r.k = 0 then
    if r.c ≤ r.s ∧ r.s - r.c = r.w then
      if r.n = 0 ∧ maintenanceFlags r.f then 0 else 2
    else 1
  else if r.c ≤ top - r.w ∧ r.c + r.w = r.s then 6 else 1

private theorem guarded (r : Row) :
    (r.c ≤ r.s ∧ r.s - r.c = r.w) ↔
      (r.c ≤ top - r.w ∧ r.c + r.w = r.s) := by
  have w : r.w ≤ top := BitVec.le_def.mpr (Nat.le_of_lt_succ r.w.isLt)
  have fit : r.c ≤ top - r.w ↔ r.c.toNat + r.w.toNat < 2^64 := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le w]
    change r.c.toNat ≤ 18446744073709551615 - r.w.toNat ↔ _
    omega
  rw [fit]
  constructor
  · rintro ⟨ok, eq⟩
    rw [← BitVec.toNat_inj, BitVec.toNat_sub_of_le ok] at eq
    have := BitVec.le_def.mp ok
    have := r.s.isLt
    have small : r.c.toNat + r.w.toNat < 2^64 := by omega
    rw [← BitVec.toNat_inj (x := r.c + r.w), BitVec.toNat_add, Nat.mod_eq_of_lt small]
    exact ⟨small, by omega⟩
  · rintro ⟨fit, eq⟩
    rw [← BitVec.toNat_inj, BitVec.toNat_add, Nat.mod_eq_of_lt fit] at eq
    have ok : r.c ≤ r.s := BitVec.le_def.mpr (by omega)
    refine ⟨ok, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_sub_of_le ok]
    omega

theorem status (space : Headroom u (rest+1)) (r : Row) :
    code r = (step u r).2 := by
  rw [← roomStepEq space]
  unfold code roomStep
  have order : (r.n = 0 ∧ maintenanceFlags r.f) ↔
      (maintenanceFlags r.f ∧ r.n = 0) := and_comm
  simp only [guarded, order]
  by_cases pay : r.k = 1
  · have flags : paymentFlags r.f ↔
        (r.f.toNat / 2 % 2 = 1 ∧ r.f.toNat % 2 = 1 ∧
        r.f.toNat / 4 % 2 ≠ 1 ∧ r.f.toNat / 8 % 2 = 1) := and_left_comm
    have other : r.k ≠ 0 := by simp [pay]
    simp only [if_pos pay, if_neg other, flags]
    repeat' split
    all_goals first | rfl | (rename_i l r; exact False.elim (l r))
                         | (rename_i l r; exact False.elim (r l))
  · simp only [pay, if_false]
    repeat' split
    all_goals rfl

/-- Index i counts the committed prefix only. Both successful completion
and rejection publish the same function of i and the deferred totals. -/
def scan (s d : Totals) (i : Nat) : List Row → Outcome Totals
  | [] => ⟨publish s d (BitVec.ofNat 64 i), BitVec.ofNat 64 i, 0⟩
  | r :: more => if code r = 0 then scan s (advance d r) (i+1) more
      else ⟨publish s d (BitVec.ofNat 64 i), BitVec.ofNat 64 i, code r⟩

theorem accepted (ok : guardOK s n) (small : n.toNat ≤ 65535)
    (committedRows : Accepted step s rows u) (len : rows.length ≤ n.toNat) :
    Live s (rows.foldl advance (initial s)) u rows.length ∧
    Headroom u (n.toNat - rows.length) ∧
    ∀ tail, scan s (initial s) 0 (rows ++ tail) =
      scan s (rows.foldl advance (initial s)) rows.length tail := by
  induction committedRows with
  | nil =>
    exact ⟨empty s, by simpa using capacity ok small, fun tail => by simp⟩
  | @snoc t next done row prior one ih =>
    simp only [List.length_append, List.length_singleton] at len ⊢
    obtain ⟨h, space, transfer⟩ := ih (by omega)
    rw [show n.toNat - done.length = n.toNat - (done.length+1)+1 by omega] at space
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨h.next (by omega) space one, roomRemaining space one, ?_⟩
    intro tail
    rw [List.append_assoc, transfer, List.singleton_append, scan, status space, one, if_pos rfl]


/-- The first nonzero validation code is returned without consuming the
offending row. No validity assumption is imposed on the remaining rows. -/
theorem exactScan (ok : guardOK s n) (small : n.toNat ≤ 65535)
    (size : rows.length = n.toNat) (run : Exact step s rows out) :
    scan s (initial s) 0 rows = out := by
  obtain ⟨done, tail, rfl, used, commit, stop⟩ := run
  rw [List.length_append] at size
  obtain ⟨h, space, transfer⟩ := accepted ok small commit (by omega)
  rw [transfer, used]
  rw [used] at h
  have restore := h.restore ok (by omega)
  cases tail with
  | nil =>
    change out.code = 0 at stop
    rw [scan, BitVec.ofNat_toNat, BitVec.setWidth_eq, restore, ← stop]
  | cons row rest =>
    have len : done.length < n.toNat := by simp only [List.length_cons] at size; omega
    rw [show n.toNat - done.length = n.toNat - (done.length+1)+1 by omega] at space
    change out.code ≠ 0 ∧ out.code ≤ 6 ∧ step out.totals row = (out.totals, out.code) at stop
    rw [scan, status space, stop.2.2, if_neg stop.1, BitVec.ofNat_toNat, BitVec.setWidth_eq, restore]

theorem batch (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n s rows out ∧
      (roomLoop step n s rows).returns .entry out ∧
      (n.valid → guardOK s n.kind → scan s (initial s) 0 rows = out) := by
  obtain ⟨out, ret, _, post⟩ := batchResult (referenceEntry n s)
    (referenceIteration step n) rfl (fun _ _ _ _ _ => rfl) size
  refine ⟨out, post, ret, fun good enough => ?_⟩
  rcases post.shape with ⟨invalid, _⟩ | ⟨_, exactRows⟩
  · exact (invalid good).elim
  · exact exactScan enough good.1 (size good) exactRows


namespace Controls

-- An unbalanced opening record at the exact fast-path boundary. The
-- first two rows force carries both when combining the deltas and when
-- adding them to the opening scheduled amount. The payment affects
-- only its own fields. The last row fails amount conservation before
-- the assessment error, so it must never enter the count.
private def opening : Totals :=
  ⟨7, limit, top, limit, top - 1, limit, top, 9, 0, 0, 0, 0⟩

private def receipts : List Row :=
  [⟨0, top, top, 0, 0, 0, 0, 4⟩, ⟨0, top, 0, top, 0, 0, 0, 4⟩,
   ⟨1, 2, 2, 0, 1, 1, 2, 11⟩, ⟨1, 1, 2, 0, 1, 1, 7, 11⟩]

example : guardOK opening 4 := by decide
example : ¬guardOK {opening with sh := limit + 1} 4 := by decide
example : scan opening (initial opening) 0 receipts =
    ⟨⟨9, limit + 2, top - 2, limit + 1, top - 2, limit + 1, top - 1,
      10, 0, 1, 0, 2⟩, 3, 1⟩ := by rfl

end Controls

#print axioms creditExact
#print axioms mergeExact
#print axioms capacity
#print axioms Live.next
#print axioms Live.receipts
#print axioms Live.amounts
#print axioms Live.restore
#print axioms status
#print axioms accepted
#print axioms exactScan
#print axioms batch
end NiuePay.Batch.DeltaLedger
