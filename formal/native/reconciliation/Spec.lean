import Batch

/-!
Independent row semantics. Counters and limbs are physical words. Carry,
conservation and overflow are tested on mathematical natural numbers.
-/
namespace NiuePay.Batch

structure Totals where
  m : Word
  sh : Word
  sl : Word
  ch : Word
  cl : Word
  wh : Word
  wl : Word
  p : Word
  qh : Word
  ql : Word
  ph : Word
  pl : Word

structure Row where
  k : BitVec 8
  s : Word
  c : Word
  w : Word
  n : Word
  ac : Word
  af : Word
  f : BitVec 8

def top : Word := 18446744073709551615

def fits (hi lo v : Word) : Prop :=
  lo.toNat + v.toNat < 2^64 ∨ hi ≠ top

instance (hi lo v : Word) : Decidable (fits hi lo v) := by unfold fits; infer_instance

def upper (hi lo v : Word) : Word :=
  if lo.toNat + v.toNat < 2^64 then hi else hi + 1

def maintenance (t : Totals) (r : Row) : Totals :=
  { t with
    m := t.m + 1,
    sh := upper t.sh t.sl r.s, sl := r.s + t.sl,
    ch := upper t.ch t.cl r.c, cl := r.c + t.cl,
    wh := upper t.wh t.wl r.w, wl := r.w + t.wl }

def payment (t : Totals) (r : Row) : Totals :=
  { t with
    p := t.p + 1,
    qh := upper t.qh t.ql r.n, ql := r.n + t.ql,
    ph := upper t.ph t.pl r.c, pl := r.c + t.pl }

def maintenanceFlags (f : BitVec 8) : Prop :=
  f.toNat % 2 ≠ 1 ∧ f.toNat / 2 % 2 ≠ 1 ∧ f.toNat / 4 % 2 = 1

def paymentFlags (f : BitVec 8) : Prop :=
  f.toNat % 2 = 1 ∧ f.toNat / 2 % 2 = 1 ∧
  f.toNat / 4 % 2 ≠ 1 ∧ f.toNat / 8 % 2 = 1

instance (f) : Decidable (maintenanceFlags f) := by unfold maintenanceFlags; infer_instance
instance (f) : Decidable (paymentFlags f) := by unfold paymentFlags; infer_instance

def step (t : Totals) (r : Row) : Totals × Nat :=
  if r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s then
    if r.k = 0 then
      if maintenanceFlags r.f ∧ r.n = 0 then
        if t.m = top then (t, 4)
        else if fits t.sh t.sl r.s ∧ fits t.ch t.cl r.c ∧ fits t.wh t.wl r.w then
          (maintenance t r, 0)
        else (t, 5)
      else (t, 2)
    else if r.k = 1 then
      if paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c then
        if t.p = top then (t, 4)
        else if fits t.qh t.ql r.n ∧ fits t.ph t.pl r.c then (payment t r, 0)
        else (t, 5)
      else (t, 3)
    else (t, 6)
  else (t, 1)

theorem stepLaw : RowLaw step := by
  constructor
  · intro t r
    unfold step
    repeat' split
    all_goals simp
  · intro t r
    unfold step
    repeat' split
    all_goals simp

end NiuePay.Batch
