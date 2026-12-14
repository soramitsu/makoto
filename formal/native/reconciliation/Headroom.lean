import Spec

/-!
The batch entry reads two counters and five high words once. Every accepted
row can increase any one of those words by at most one. This file proves
the fast loop and its checked fallback at the row and batch semantics of
Spec and Batch. It makes no assumption that the starting totals are zero.
-/
namespace NiuePay.Batch

/-- Unsigned comparisons performed at entry, before the first row. -/
def hasRoom (t : Totals) (count : Word) : Prop :=
  let limit := top - count
  t.m ≤ limit ∧ t.sh ≤ limit ∧ t.ch ≤ limit ∧ t.wh ≤ limit ∧
    t.p ≤ limit ∧ t.qh ≤ limit ∧ t.ph ≤ limit

instance (t count) : Decidable (hasRoom t count) := by
  unfold hasRoom
  dsimp
  infer_instance

/-- Mathematical bounds for the unprocessed suffix, including the current row. -/
def Headroom (t : Totals) (count : Nat) : Prop :=
  t.m.toNat + count ≤ top.toNat ∧ t.sh.toNat + count ≤ top.toNat ∧
  t.ch.toNat + count ≤ top.toNat ∧ t.wh.toNat + count ≤ top.toNat ∧
  t.p.toNat + count ≤ top.toNat ∧ t.qh.toNat + count ≤ top.toNat ∧
  t.ph.toNat + count ≤ top.toNat

private theorem limit_iff (x n : Word) :
    x ≤ top - n ↔ x.toNat + n.toNat ≤ top.toNat := by
  have hn : n.toNat ≤ top.toNat := Nat.le_of_lt_succ n.isLt
  rw [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hn)]
  omega

theorem hasRoom_iff (t : Totals) (count : Word) :
    hasRoom t count ↔ Headroom t count.toNat := by
  simp only [hasRoom, limit_iff, Headroom]

/-- The low addition is modular. Detect its carry by comparing the two
low words and add that single bit to the high word without a guard. -/
def roomUpper (hi lo v : Word) : Word :=
  hi + (if lo + v < lo then 1 else 0)

theorem roomUpper_eq (hi lo v : Word) : roomUpper hi lo v = upper hi lo v := by
  unfold roomUpper upper
  simp only [BitVec.lt_def, BitVec.toNat_add]
  by_cases small : lo.toNat + v.toNat < 2^64
  · rw [if_pos small, Nat.mod_eq_of_lt small, if_neg (by omega)]
    exact BitVec.add_zero hi
  · have := lo.isLt
    have := v.isLt
    rw [if_neg small, Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
      Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

private def roomMaintenance (t : Totals) (r : Row) : Totals :=
  { t with
    m := t.m + 1,
    sh := roomUpper t.sh t.sl r.s, sl := t.sl + r.s,
    ch := roomUpper t.ch t.cl r.c, cl := t.cl + r.c,
    wh := roomUpper t.wh t.wl r.w, wl := t.wl + r.w }

private def roomPayment (t : Totals) (r : Row) : Totals :=
  { t with
    p := t.p + 1,
    qh := roomUpper t.qh t.ql r.n, ql := t.ql + r.n,
    ph := roomUpper t.ph t.pl r.c, pl := t.pl + r.c }

private theorem maintenance_eq (t : Totals) (r : Row) :
    roomMaintenance t r = maintenance t r := by
  simp only [roomMaintenance, maintenance, roomUpper_eq, BitVec.add_comm]

private theorem payment_eq (t : Totals) (r : Row) :
    roomPayment t r = payment t r := by
  simp only [roomPayment, payment, roomUpper_eq, BitVec.add_comm]

/-- The payment branch checks the assessed bit before the hash bit. -/
private def roomFlags (f : BitVec 8) : Prop :=
  f.toNat / 2 % 2 = 1 ∧ f.toNat % 2 = 1 ∧
    f.toNat / 4 % 2 ≠ 1 ∧ f.toNat / 8 % 2 = 1

private instance (f) : Decidable (roomFlags f) := by unfold roomFlags; infer_instance

private theorem flags_eq (f) : roomFlags f ↔ paymentFlags f := by
  unfold roomFlags paymentFlags
  exact and_left_comm

/-- The waiver and conservation checks precede all other diagnostics.
Only the counter and high-limb overflow checks are omitted. -/
def roomStep (t : Totals) (r : Row) : Totals × Nat :=
  if r.k = 0 then
    if r.c ≤ top - r.w ∧ r.c + r.w = r.s then
      if maintenanceFlags r.f ∧ r.n = 0 then (roomMaintenance t r, 0) else (t, 2)
    else (t, 1)
  else if r.k = 1 then
    if r.w ≠ 0 then
      if r.c ≤ top - r.w ∧ r.c + r.w = r.s then (t, 3) else (t, 1)
    else if r.s ≠ r.c then (t, 1)
    else if roomFlags r.f ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c then
      (roomPayment t r, 0)
    else (t, 3)
  else if r.c ≤ top - r.w ∧ r.c + r.w = r.s then (t, 6) else (t, 1)

private theorem conserves_iff (r : Row) :
    (r.c ≤ top - r.w ∧ r.c + r.w = r.s) ↔
    (r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s) := by
  rw [limit_iff, BitVec.add_comm r.c]
  exact and_congr_left fun _ => Nat.le_iff_lt_add_one

variable {t u : Totals} {r : Row} {remaining : Nat}

private theorem notFull {x : Word} (h : x.toNat + (remaining + 1) ≤ top.toNat) :
    x ≠ top := by
  intro eq
  subst x
  omega

/-- All guarded additions must fit, even for arbitrary low words and
maximum row amounts. In particular, no refusal is reassigned code 4 or 5. -/
theorem roomStepEq (h : Headroom t (remaining + 1)) (r : Row) :
    roomStep t r = step t r := by
  obtain ⟨m, sh, ch, wh, p, qh, ph⟩ := h
  have sok : fits t.sh t.sl r.s := .inr (notFull sh)
  have cok : fits t.ch t.cl r.c := .inr (notFull ch)
  have wok : fits t.wh t.wl r.w := .inr (notFull wh)
  have qok : fits t.qh t.ql r.n := .inr (notFull qh)
  have pok : fits t.ph t.pl r.c := .inr (notFull ph)
  simp only [roomStep, step, if_neg (notFull m), if_neg (notFull p), sok, cok, wok,
    qok, pok, and_self, if_true, conserves_iff, maintenance_eq, payment_eq, flags_eq]
  by_cases maint : r.k = 0
  · simp only [if_pos maint]
  by_cases pay : r.k = 1
  · by_cases waived : r.w = 0
    · simp [pay, waived, r.c.isLt, show r.s = r.c ↔ r.c = r.s from eq_comm]
    · simp only [if_neg maint, if_pos pay, if_pos (show r.w ≠ 0 from waived), waived,
        false_and, and_false, if_false]
  · simp only [if_neg maint, if_neg pay]

private theorem bumpRoom {x : Word} (h : x.toNat + (remaining + 1) ≤ top.toNat) :
    (x + 1).toNat + remaining ≤ top.toNat := by
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl]
  have := Nat.mod_le (x.toNat + 1) (2^64)
  omega

private theorem upperRoom {x : Word} (h : x.toNat + (remaining + 1) ≤ top.toNat)
    (lo v : Word) : (upper x lo v).toNat + remaining ≤ top.toNat := by
  unfold upper
  split
  · omega
  · exact bumpRoom h

private theorem keepRoom {x : Word} (h : x.toNat + (remaining + 1) ≤ top.toNat) :
    x.toNat + remaining ≤ top.toNat := by omega

/-- Each committed row consumes at most one unit of the reserved space.
On refusal the checked and fast steps both return the unmodified totals. -/
theorem roomRemaining (h : Headroom t (remaining + 1))
    (commit : step t r = (u, 0)) : Headroom u remaining := by
  have changed : u = maintenance t r ∨ u = payment t r := by
    unfold step at commit
    repeat' split at commit
    all_goals cases commit
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨m, sh, ch, wh, p, qh, ph⟩ := h
  rcases changed with rfl | rfl
  · exact ⟨bumpRoom m, upperRoom sh _ _, upperRoom ch _ _, upperRoom wh _ _,
      keepRoom p, keepRoom qh, keepRoom ph⟩
  · exact ⟨keepRoom m, keepRoom sh, keepRoom ch, keepRoom wh,
      bumpRoom p, upperRoom qh _ _, upperRoom ph _ _⟩

/-- Keep the usual shape gates and exits. The mode is selected once from
the original totals and count and is fixed for the entire run. -/
def roomLoop (row : Totals → Row → Totals × Nat) (n : Lengths) (t : Totals)
    (rows : List Row) : Machine Totals (Phase Totals) :=
  batchMachine (referenceEntry n t) (referenceIteration row n) rows

def roomMachine (n : Lengths) (t : Totals) (rows : List Row) :
    Machine Totals (Phase Totals) :=
  if hasRoom t n.kind then roomLoop roomStep n t rows else roomLoop step n t rows

private def Reserved (n : Lengths) : Phase Totals → Prop
  | .head i t => n.valid ∧ i.toNat < n.kind.toNat ∧ Headroom t (n.kind.toNat - i.toNat)
  | _ => True

variable {n : Lengths} {rows : List Row} {out : Outcome Totals}

private theorem synchronized (h : Headroom t n.kind.toNat) {a b : Phase Totals}
    (ok : Reserved n a)
    (edge : (roomLoop step n t rows).next a = some b) :
    (roomLoop roomStep n t rows).next a = some b ∧ Reserved n b := by
  cases a with
  | returned => cases edge
  | entry =>
    refine ⟨edge, ?_⟩
    change some (referenceEntry n t).phase = some b at edge
    rw [← Option.some.inj edge]
    unfold referenceEntry
    split
    · rename_i shape
      split
      · trivial
      · rename_i nonzero
        have pos : 0 < n.kind.toNat := Nat.pos_of_ne_zero
          (fun zero => nonzero (BitVec.eq_of_toNat_eq zero))
        exact ⟨shape, pos, by simpa using h⟩
    · trivial
  | head i u =>
    obtain ⟨shape, lt, rest⟩ := ok
    have diff : n.kind.toNat - i.toNat = n.kind.toNat - (i.toNat + 1) + 1 := by omega
    rw [diff] at rest
    simp only [roomLoop, batchMachine] at edge ⊢
    cases read : rows[i.toNat]? with
    | none => simp [read] at edge
    | some row =>
      simp only [read, Option.map_some, referenceIteration] at edge
      simp only [Option.map_some, referenceIteration, roomStepEq rest]
      refine ⟨edge, ?_⟩
      rw [← Option.some.inj edge]
      split
      · rename_i commit
        split
        · trivial
        · rename_i more
          have ne : (i + 1).toNat ≠ n.kind.toNat :=
            fun same => more (BitVec.eq_of_toNat_eq same)
          have next := increment shape lt
          refine ⟨shape, by omega, ?_⟩
          rw [next]
          exact roomRemaining rest (Prod.ext rfl commit)
      · trivial

/-- Replay every reached transition of the checked loop on the fast path.
The shape and remaining-space facts are needed only at reached heads. -/
theorem roomFast (h : Headroom t n.kind.toNat)
    (run : (roomLoop step n t rows).returns .entry out) :
    (roomLoop roomStep n t rows).returns .entry out := by
  obtain ⟨last, path, stopped, seen⟩ := run
  have transfer : (roomLoop roomStep n t rows).path .entry last ∧ Reserved n last := by
    clear stopped seen
    induction path with
    | single edge =>
      obtain ⟨edge', inv⟩ := synchronized h (by trivial) edge
      exact ⟨.single edge', inv⟩
    | tail _ edge ih =>
      obtain ⟨edge', inv⟩ := synchronized h ih.2 edge
      exact ⟨.tail ih.1 edge', inv⟩
  refine ⟨last, transfer.1, ?_, seen⟩
  cases last with
  | entry | head => cases seen
  | returned => rfl

/-- For every start state and batch, both machines terminate with the same
unique outcome. Exact includes the ordered prefix and the code of the first
uncommitted row. Malformed shapes always return the original totals. -/
theorem headroomBatch (n : Lengths) (t : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, ((¬n.valid ∧ out = ⟨t, 0, 7⟩) ∨ (n.valid ∧ Exact step t rows out)) ∧
      (roomLoop step n t rows).returns .entry out ∧
      (roomMachine n t rows).returns .entry out ∧
      ∀ other, (roomLoop step n t rows).returns .entry other ∨
        (roomMachine n t rows).returns .entry other → out = other := by
  obtain ⟨out, checked, post⟩ :=
    recordBatchPure (referenceEntry n t) (referenceIteration step n)
      rfl (fun _ _ _ _ _ => rfl) stepLaw size
  have selected : (roomMachine n t rows).returns .entry out := by
    unfold roomMachine
    split
    · rename_i yes
      exact roomFast ((hasRoom_iff _ _).mp yes) checked
    · exact checked
  refine ⟨out, post, checked, selected, ?_⟩
  rintro other (left | right)
  · exact checked.unique left
  · exact selected.unique right

#print axioms hasRoom_iff
#print axioms roomStepEq
#print axioms roomRemaining
#print axioms roomFast
#print axioms headroomBatch
end NiuePay.Batch
