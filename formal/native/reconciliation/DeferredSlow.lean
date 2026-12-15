import DeferredFrame

/-!
Execution from the checked loop's first indexed read. The candidate
follows the actual comparison order and all overflow branches. Even
when several maintenance sums overflow, the spill and register restores
must yield the entire unmodified input record at the return.
-/
namespace NiuePay.A64.Deferred
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def reject (d : Totals) (i : Word) (status : Nat) : Option Stop :=
  some (.done ⟨d, i, status⟩)

private def commit (n : Lengths) (i : Word) (t : Totals) : Option Stop :=
  if n.kind = i + 1 then some (.done ⟨t, n.kind, 0⟩)
  else some (.slow (i + 1) t)

private def bump (hi lo v : Word) : Word :=
  hi + (if ¬ v.toNat + lo.toNat < 2^64 then 1 else 0)

private def validateSum (r : Row) (bad : Nat) :=
  if (if ¬r.w.toNat + r.c.toNat < 2^64 then (1 : Word) else 0) = 0 then
    if r.w + r.c = r.s then bad else 1
  else 1

private def charge (n : Lengths) (d : Totals) (i : Word) (r : Row) : Option Stop :=
  if r.c ≤ r.s then
    if r.s - r.c = r.w ∧ r.f.toNat % 8 = 4 then
      if r.n = 0 then
        if d.m + 1 = 0 then reject d i 4
        else if (¬r.w.toNat + d.wl.toNat < 2^64) ∧ d.wh = top then reject d i 5
        else if (¬r.s.toNat + d.sl.toNat < 2^64) ∧ d.sh = top then reject d i 5
        else if (¬r.c.toNat + d.cl.toNat < 2^64) ∧ d.ch = top then reject d i 5
        else commit n i
          ⟨d.m + 1, bump d.sh d.sl r.s, r.s + d.sl, bump d.ch d.cl r.c, r.c + d.cl,
           bump d.wh d.wl r.w, r.w + d.wl, d.p, d.qh, d.ql, d.ph, d.pl⟩
      else reject d i 2
    else reject d i (if r.s - r.c = r.w then 2 else 1)
  else reject d i 1

private def transferPayment (n : Lengths) (d : Totals) (i : Word) (r : Row) : Option Stop :=
  if r.w = 0 then
    if r.s = r.c ∧ r.f.toNat % 16 = 11 then
      if r.n = 0 then reject d i 3
      else if r.ac = r.n then
        if r.af = r.s then
          if d.p + 1 = 0 then reject d i 4
          else if (¬r.n.toNat + d.ql.toNat < 2^64) ∧ d.qh = top then reject d i 5
          else if (¬r.s.toNat + d.pl.toNat < 2^64) ∧ d.ph = top then reject d i 5
          else commit n i
            ⟨d.m, d.sh, d.sl, d.ch, d.cl, d.wh, d.wl, d.p + 1,
             bump d.qh d.ql r.n, r.n + d.ql, bump d.ph d.pl r.s, r.s + d.pl⟩
        else reject d i 3
      else reject d i 3
    else reject d i (if r.s = r.c then 3 else 1)
  else reject d i (validateSum r 3)

private def checkedTree (n : Lengths) (d : Totals) (i : Word) (r : Row) : Option Stop :=
  if r.k.toNat = 1 then transferPayment n d i r
  else if r.k.toNat = 0 then charge n d i r
  else reject d i (validateSum r 6)

private theorem lifted (n : Lengths) (d : Totals) (i : Word) (r : Row) :
    slowPath code n d i r = checkedTree n d i r := by
  rw [show code = fun j => llvm[j]? from funext codeEq]
  rfl

private def deliver (n : Lengths) (i : Word) (result : Totals × Nat) : Option Stop :=
  if result.2 = 0 then commit n i result.1 else reject result.1 i result.2

private theorem delivered (n : Lengths) (d : Totals) (i : Word) (r : Row) :
    deliver n i (step d r) = some (pack d (slowSpec n d i r)) := by
  unfold slowSpec
  cases step d r with
  | mk t rc =>
    by_cases status : rc = 0 <;> by_cases last : n.kind = i + 1 <;>
      simp only [deliver, commit, status, show i + 1 = n.kind ↔ n.kind = i + 1 from eq_comm,
        last, if_true, if_false, eq_self] <;> rfl

private theorem counter (x : Word) : x + 1 = 0 ↔ x = top := by
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_eq (x := x) (y := top)]
  change (x.toNat + 1) % 18446744073709551616 = 0 ↔ x.toNat = 18446744073709551615
  omega

private theorem high (hi lo v : Word) : bump hi lo v = upper hi lo v := by
  unfold bump upper
  rw [Nat.add_comm v.toNat, ite_not]
  split <;> simp

private theorem overflow (hi lo v : Word) :
    ((¬ v.toNat + lo.toNat < 2^64) ∧ hi = top) ↔ ¬ fits hi lo v := by
  simp [fits, Nat.add_comm v.toNat, not_or]

private theorem mFlag (r : Row) : r.f.toNat % 8 = 4 ↔ maintenanceFlags r.f := by
  unfold maintenanceFlags
  omega

private theorem pFlag (r : Row) : r.f.toNat % 16 = 11 ↔ paymentFlags r.f := by
  unfold paymentFlags
  omega

/-- The guarded difference tests conservation without admitting a wrapped sum. -/
private theorem difference (r : Row) :
    (r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s) ↔
    (r.c ≤ r.s ∧ r.s - r.c = r.w) := by
  rw [BitVec.add_comm r.w r.c]
  constructor
  · rintro ⟨fit, eq⟩
    rw [← BitVec.toNat_inj, BitVec.toNat_add, Nat.mod_eq_of_lt fit] at eq
    have ok : r.c ≤ r.s := BitVec.le_def.mpr (by omega)
    refine ⟨ok, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_sub_of_le ok]
    omega
  · rintro ⟨ok, eq⟩
    rw [← BitVec.toNat_inj, BitVec.toNat_sub_of_le ok] at eq
    have := BitVec.le_def.mp ok
    have small : r.c.toNat + r.w.toNat < 2^64 := by omega
    rw [← BitVec.toNat_inj (x := r.c + r.w), BitVec.toNat_add, Nat.mod_eq_of_lt small]
    exact ⟨small, by omega⟩

private theorem validation (r : Row) (bad : Nat) :
    validateSum r bad =
    if r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s then bad else 1 := by
  by_cases ok : r.c.toNat + r.w.toNat < 2^64 <;>
    simp [validateSum, Nat.add_comm r.w.toNat, ok]

private theorem splitAnd {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases a : p <;> simp [a]

private theorem chargeEq (n : Lengths) (d : Totals) (i : Word) (r : Row) (k : r.k = 0) :
    charge n d i r = deliver n i (step d r) := by
  have order : (fits d.sh d.sl r.s ∧ fits d.ch d.cl r.c ∧ fits d.wh d.wl r.w) ↔
      (fits d.wh d.wl r.w ∧ fits d.sh d.sl r.s ∧ fits d.ch d.cl r.c) :=
    ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  simp only [charge, step, k, eq_self, if_true, difference, order, mFlag, overflow,
    counter, high, ite_not, splitAnd, apply_ite (deliver n i)]
  by_cases ok : r.s - r.c = r.w <;> simp only [ok, if_true, if_false] <;> rfl

private theorem payEq (n : Lengths) (d : Totals) (i : Word) (r : Row) (k : r.k = 1) :
    transferPayment n d i r = deliver n i (step d r) := by
  by_cases zero : r.w = 0
  · have test : (r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s) ↔ r.s = r.c := by
      simp [zero, show r.c.toNat < 18446744073709551616 from r.c.isLt, eq_comm]
    simp only [transferPayment, if_pos zero, step, k, BitVec.reduceEq, eq_self,
      if_true, if_false, test, pFlag, overflow, counter, high, ite_not,
      ne_eq, splitAnd, apply_ite (deliver n i)]
    by_cases conserved : r.s = r.c <;> simp only [conserved, eq_self, if_true, if_false] <;> rfl
  · simp only [transferPayment, validation, step, k, BitVec.reduceEq, eq_self,
      if_true, if_false, zero, and_false, false_and]
    split <;> rfl

private theorem refineTree (n : Lengths) (d : Totals) (i : Word) (r : Row) :
    checkedTree n d i r = deliver n i (step d r) := by
  unfold checkedTree
  simp only [show r.k.toNat = 0 ↔ r.k = 0 from (BitVec.toNat_eq (x := r.k) (y := 0)).symm,
      show r.k.toNat = 1 ↔ r.k = 1 from (BitVec.toNat_eq (x := r.k) (y := 1)).symm]
  split
  · apply payEq; assumption
  split
  · apply chargeEq; assumption
  simp only [validation, step, *, if_false]
  split <;> rfl

/-- From the physical slow head, including both spills and the restored
callee-save registers, execution either exits with the specified outcome
or starts the checked loop again with all twelve updated words. -/
theorem slowEq (n : Lengths) (d : Totals) (i : Word) (r : Row) :
    slowPath code n d i r = some (pack d (slowSpec n d i r)) := by
  rw [lifted, refineTree, delivered]

#print axioms slowEq
end NiuePay.A64.Deferred
