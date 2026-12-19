import BlockedLoop
import DeltaChecked

/-! Connect the grouped arithmetic to the checked Core row projection
and the existing batch specification, including physical counter and
limb values. The caller supplies typed rows and their column lengths. -/
namespace NiuePay.BlockedSource
open BlockedTotals BlockedRow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def raw (r : Batch.Row) : Raw := ⟨r.k,r.s,r.c,r.w,r.n,r.ac,r.af,r.f⟩
def input (r : Raw) : Batch.Row := ⟨r.k,r.s,r.c,r.w,r.n,r.ac,r.af,r.f⟩

def unpack (t : Batch.Totals) : Totals :=
  ⟨t.m.toNat, Batch.wide t.sh t.sl, Batch.wide t.ch t.cl, Batch.wide t.wh t.wl,
   t.p.toNat, Batch.wide t.qh t.ql, Batch.wide t.ph t.pl⟩

def observe (out : Batch.Outcome Batch.Totals) : Result :=
  ⟨unpack out.totals, out.accepted.toNat, out.code⟩

def high (n : Nat) := BitVec.ofNat 64 (n / 2^64)
def low (n : Nat) := BitVec.ofNat 64 n

def pack (out : Result) : Batch.Outcome Batch.Totals :=
  let t := out.totals
  ⟨⟨low t.maintenance, high t.scheduled, low t.scheduled, high t.received, low t.received,
    high t.forgiven, low t.forgiven, low t.payments, high t.qualifying, low t.qualifying,
    high t.credited, low t.credited⟩, low out.accepted, out.code⟩

theorem limbs (hi lo : Batch.Word) :
    high (Batch.wide hi lo) = hi ∧ low (Batch.wide hi lo) = lo := by
  have := hi.isLt
  have := lo.isLt
  simp only [high, low, Batch.wide, BitVec.toNat_eq, BitVec.toNat_ofNat]
  omega

theorem restore (out : Batch.Outcome Batch.Totals) : pack (observe out) = out := by
  have same (x : Batch.Word) : low x.toNat = x := by
    rw [low, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [pack, observe, unpack, same, (limbs _ _).1, (limbs _ _).2]

private theorem wideBound (hi lo : Batch.Word) : Batch.wide hi lo < 2^128 := by
  have := hi.isLt
  have := lo.isLt
  unfold Batch.wide
  omega

theorem inRange (t : Batch.Totals) : fits (unpack t) :=
  ⟨⟨t.m.isLt,t.p.isLt⟩, wideBound _ _, wideBound _ _, wideBound _ _,
    wideBound _ _, wideBound _ _⟩

theorem fitsIff (hi lo v : Batch.Word) :
    Batch.wide hi lo + v.toNat < 2^128 ↔ Batch.fits hi lo v := by
  have := hi.isLt
  have := lo.isLt
  have := v.isLt
  rw [Batch.wide, Batch.fits, ne_eq, BitVec.toNat_eq,
      show Batch.top.toNat = 2^64 - 1 from rfl]
  omega

private theorem countIff (x : Batch.Word) : x.toNat + 1 < 2^64 ↔ x ≠ Batch.top := by
  have := x.isLt
  rw [ne_eq, BitVec.toNat_eq, show Batch.top.toNat = 2^64 - 1 from rfl]
  omega

private theorem bump {x : Batch.Word} (ok : x ≠ Batch.top) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : Batch.Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt ((countIff x).mpr ok)]

theorem credit {hi lo v : Batch.Word} (ok : Batch.fits hi lo v) :
    Batch.wide (Batch.upper hi lo v) (v + lo) = Batch.wide hi lo + v.toNat := by
  have := lo.isLt
  have := v.isLt
  simp only [Batch.wide, Batch.upper, BitVec.toNat_add]
  split
  · omega
  · next carry =>
    rw [bump (Or.resolve_left ok carry)]
    omega

theorem status (r : Batch.Row) :
    code (raw r) = if r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s then
      if r.k = 0 then (if Batch.maintenanceFlags r.f ∧ r.n = 0 then 0 else 2)
      else if r.k = 1 then
        (if Batch.paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c then 0 else 3)
      else 6
    else 1 := by
  have cons : conserved (raw r) ↔ r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s := by
    have := r.s.isLt
    simp only [conserved, raw, BitVec.toNat_eq, BitVec.toNat_add]
    omega
  have m : maintOK (raw r) ↔ Batch.maintenanceFlags r.f ∧ r.n = 0 := by
    simp [maintOK, raw, maintBits, Batch.maintenanceFlags, and_assoc, and_comm]
  have p : (raw r).w = 0#64 ∧ payOK (raw r) ↔
      Batch.paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c := by
    simp [payOK, raw, payBits, Batch.paymentFlags, and_assoc, and_comm, and_left_comm]
  simp only [priority, cons, m, p]
  rfl

def attempt (t : Totals) (r : Raw) (v : Nat) : Result :=
  if v ≠ 0 then ⟨t,0,v⟩
  else if ¬ counts (sourceStep t r) then ⟨t,0,4⟩
  else if ¬ wide (sourceStep t r) then ⟨t,0,5⟩
  else ⟨sourceStep t r,1,0⟩

def decision (p : Batch.Totals × Nat) : Result :=
  ⟨unpack p.1, if p.2 = 0 then 1 else 0, p.2⟩

private theorem maint (t : Batch.Totals) (r : Batch.Row) (k : r.k = 0) :
    attempt (unpack t) (raw r) 0 = decision
      (if t.m = Batch.top then (t,4)
       else if Batch.fits t.sh t.sl r.s ∧ Batch.fits t.ch t.cl r.c ∧ Batch.fits t.wh t.wl r.w then
         (Batch.maintenance t r,0) else (t,5)) := by
  have c : counts (sourceStep (unpack t) (raw r)) ↔ t.m ≠ Batch.top := by
    simp [counts, sourceStep, unpack, raw, k, t.p.isLt]
    exact countIff t.m
  have w : wide (sourceStep (unpack t) (raw r)) ↔
      Batch.fits t.sh t.sl r.s ∧ Batch.fits t.ch t.cl r.c ∧ Batch.fits t.wh t.wl r.w := by
    simp only [wide, sourceStep, unpack, raw, k, BitVec.reduceEq, if_false, fitsIff,
               wideBound, and_true]
  by_cases full : t.m = Batch.top
  · simp [attempt, c, full, decision]
  by_cases pass : Batch.fits t.sh t.sl r.s ∧ Batch.fits t.ch t.cl r.c ∧ Batch.fits t.wh t.wl r.w
  · simp [attempt, c, w, full, pass, decision]
    simp [sourceStep, unpack, raw, k, Batch.maintenance, -BitVec.toNat_add, credit pass.1,
          credit pass.2.1, credit pass.2.2]
    exact (bump full).symm
  · simp [attempt, c, w, full, pass, decision]

private theorem pay (t : Batch.Totals) (r : Batch.Row) (k : r.k = 1) :
    attempt (unpack t) (raw r) 0 = decision
      (if t.p = Batch.top then (t,4)
       else if Batch.fits t.qh t.ql r.n ∧ Batch.fits t.ph t.pl r.c then
         (Batch.payment t r,0) else (t,5)) := by
  have c : counts (sourceStep (unpack t) (raw r)) ↔ t.p ≠ Batch.top := by
    simp [counts, sourceStep, unpack, raw, k, t.m.isLt]
    exact countIff t.p
  have w : wide (sourceStep (unpack t) (raw r)) ↔
      Batch.fits t.qh t.ql r.n ∧ Batch.fits t.ph t.pl r.c := by
    rw [sourceStep, if_pos (show (raw r).k = 1#8 from k)]
    simp only [wide, unpack, raw, fitsIff, wideBound, true_and]
  by_cases full : t.p = Batch.top
  · simp [attempt, c, full, decision]
  by_cases pass : Batch.fits t.qh t.ql r.n ∧ Batch.fits t.ph t.pl r.c
  · simp [attempt, c, w, full, pass, decision]
    simp [sourceStep, unpack, raw, k, Batch.payment, -BitVec.toNat_add, credit pass.1, credit pass.2]
    exact (bump full).symm
  · simp [attempt, c, w, full, pass, decision]

theorem one (t : Batch.Totals) (r : Batch.Row) :
    scalar (unpack t) [row (raw r)] = decision (Batch.step t r) := by
  rw [firstCode]
  change attempt (unpack t) (raw r) (code (raw r)) = _
  rw [status, Batch.step]
  split
  · split
    · split
      · exact maint t r (by assumption)
      · rfl
    · split
      · split
        · exact pay t r (by assumption)
        · rfl
      · rfl
  · rfl

/-- The checked row helper is total for every input. Its physical update,
acceptance bit and status agree with the grouped proof's scalar fallback. -/
theorem coreRow (t : Batch.Totals) (r : Raw) :
    (Batch.DeltaChecked.rowCore t (input r)).map decision =
      some (scalar (unpack t) [row r]) := by
  rw [Batch.DeltaChecked.rowEq, Option.map_some, ← one]
  rfl

def checkedStep (t : Batch.Totals) (r : Batch.Row) : Batch.Totals × Nat :=
  (Batch.DeltaChecked.rowCore t r).get (by rw [Batch.DeltaChecked.rowEq]; rfl)

theorem checkedStepEq : checkedStep = Batch.step := by
  funext t r
  simp [checkedStep, Batch.DeltaChecked.rowEq]

def indexed (r : Batch.Row) := row (raw r)

private theorem head (s : Batch.Totals) (r : Batch.Row) (tail : List Batch.Row) :
    scalar (unpack s) ((r::tail).map indexed) =
      if (Batch.step s r).2 = 0 then
        offset 1 (scalar (unpack (Batch.step s r).1) (tail.map indexed))
      else decision (Batch.step s r) := by
  have compose (t : Totals) (x : Row) (xs : List Row) :
      scalar t (x::xs) =
        if (scalar t [x]).code = 0 then offset 1 (scalar (scalar t [x]).totals xs)
        else scalar t [x] := by
    simp only [scalar]
    split
    · simp
    split
    · rfl
    split <;> rfl
  rw [List.map_cons, compose, indexed, one]
  rfl

theorem accepted {s u : Batch.Totals} {rs : List Batch.Row}
    (ok : Batch.Accepted Batch.step s rs u) (tail : List Batch.Row) :
    scalar (unpack s) ((rs ++ tail).map indexed) =
      offset rs.length (scalar (unpack u) (tail.map indexed)) := by
  induction ok generalizing tail with
  | nil => simp [offset]
  | @snoc t next done r _ commit ih =>
    rw [List.append_assoc, ih, List.singleton_append, head, commit]
    simp [offset, Nat.add_assoc]

theorem exactResult {s : Batch.Totals} {rs : List Batch.Row}
    {out : Batch.Outcome Batch.Totals} (ok : Batch.Exact Batch.step s rs out) :
    scalar (unpack s) (rs.map indexed) = observe out := by
  obtain ⟨done,rest,rfl,used,history,stop⟩ := ok
  rw [accepted history, used]
  cases rest with
  | nil =>
    change out.code = 0 at stop
    simp [scalar, offset, observe, stop]
  | cons r tail =>
    change out.code ≠ 0 ∧ out.code ≤ 6 ∧ Batch.step out.totals r = (out.totals, out.code) at stop
    rw [head, stop.2.2]
    simp [decision, offset, observe, stop.1]

def inputs (tail : List Raw) (groups : List (List BlockedLoop.Octet)) :=
  ((groups.map BlockedLoop.rows).flatten ++ tail).map input

def execute (n : Batch.Lengths) (s : Batch.Totals) (tail : List Raw)
    (groups : List (List BlockedLoop.Octet)) : Result :=
  if n.valid then BlockedLoop.run (unpack s) tail groups else ⟨unpack s,0,7⟩

theorem correspondence (n : Batch.Lengths) (s : Batch.Totals) (tail : List Raw)
    (groups : List (List BlockedLoop.Octet)) (out : Batch.Outcome Batch.Totals)
    (h : Batch.BatchPost n s (inputs tail groups) out) :
    execute n s tail groups = observe out := by
  rcases h.shape with ⟨bad,rfl⟩ | ⟨good,ok⟩
  · rw [execute, if_neg bad]
    rfl
  · rw [execute, if_pos good, BlockedLoop.replay _ _ _ (inRange s), ← exactResult ok,
        inputs, List.map_map]
    rfl

/-- The projected grouped output, including all twelve ledger words,
is the unique result of the reference loop over the projected Core row.
The length condition is needed only on well-shaped descriptors. -/
theorem batch (n : Batch.Lengths) (s : Batch.Totals) (tail : List Raw)
    (groups : List (List BlockedLoop.Octet))
    (size : n.valid → (inputs tail groups).length = n.kind.toNat) :
    let rs := inputs tail groups
    let machine := Batch.batchMachine (Batch.referenceEntry n s)
      (Batch.referenceIteration checkedStep n) rs
    let out := pack (execute n s tail groups)
    machine.returns .entry out ∧ (∀ other, machine.returns .entry other → out = other) ∧
      Batch.BatchPost n s rs out := by
  obtain ⟨out,ret,unique,post⟩ := Batch.batchResult (Batch.referenceEntry n s)
    (Batch.referenceIteration Batch.step n) rfl (fun _ _ _ _ _ => rfl) size
  dsimp only
  rw [checkedStepEq, correspondence n s tail groups out post, restore]
  exact ⟨ret,unique,post⟩

#print axioms limbs
#print axioms restore
#print axioms inRange
#print axioms fitsIff
#print axioms credit
#print axioms status
#print axioms one
#print axioms coreRow
#print axioms checkedStepEq
#print axioms accepted
#print axioms exactResult
#print axioms correspondence
#print axioms batch
end NiuePay.BlockedSource
