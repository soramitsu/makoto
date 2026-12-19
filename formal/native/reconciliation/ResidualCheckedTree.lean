import ResidualCheckedCode

namespace NiuePay.A64.Residual.Checked
open NiuePay.Batch
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768

def reject (d : Totals) (i : Word) (status : Nat) : Option Adaptive.Stop :=
  some (.done ⟨d, i, status⟩)

def commit (n : Lengths) (i : Word) (t : Totals) : Option Adaptive.Stop :=
  if n.kind = i + 1 then some (.done ⟨t, n.kind, 0⟩)
  else some (.loop .checked (i + 1) t)

def bump (hi lo v : Word) : Word :=
  hi + (if ¬v.toNat + lo.toNat < 2^64 then 1 else 0)

def overflowed (hi lo v : Word) : Prop :=
  (if (¬v.toNat + lo.toNat < 2^64) ∧ hi = top then (1 : Word) else 0).toNat % 2 = 1

instance (hi lo v) : Decidable (overflowed hi lo v) := by
  unfold overflowed
  infer_instance

def validateSum (r : Row) (bad : Word) :=
  (if (if ¬r.w.toNat + r.c.toNat < 2^64 then (1 : Word) else 0).toNat % 2 = 0 then
    if r.w + r.c = r.s then bad else 1
  else 1).toNat

def charge (n : Lengths) (d : Totals) (i : Word) (r : Row) : Option Adaptive.Stop :=
  if r.c ≤ r.s then
    if r.s - r.c = r.w ∧ flag r.f 8 = 4 then
      if r.n = 0 then
        if d.m + 1 = 0 then reject d i 4
        else if overflowed d.wh d.wl r.w then reject d i 5
        else if overflowed d.sh d.sl r.s then reject d i 5
        else if overflowed d.ch d.cl r.c then reject d i 5
        else commit n i
          ⟨d.m + 1, bump d.sh d.sl r.s, r.s + d.sl, bump d.ch d.cl r.c, r.c + d.cl,
           bump d.wh d.wl r.w, r.w + d.wl, d.p, d.qh, d.ql, d.ph, d.pl⟩
      else reject d i 2
    else reject d i ((1 : Word) + if r.s - r.c = r.w then 1 else 0).toNat
  else reject d i 1

def transfer (n : Lengths) (d : Totals) (i : Word) (r : Row) : Option Adaptive.Stop :=
  if r.w = 0 then
    if r.s = r.c ∧ flag r.f 16 = 11 then
      if r.n = 0 then reject d i 3
      else if r.ac = r.n then
        if r.af = r.s then
          if d.p + 1 = 0 then reject d i 4
          else if overflowed d.qh d.ql r.n then reject d i 5
          else if overflowed d.ph d.pl r.s then reject d i 5
          else commit n i
            ⟨d.m, d.sh, d.sl, d.ch, d.cl, d.wh, d.wl, d.p + 1,
             bump d.qh d.ql r.n, r.n + d.ql, bump d.ph d.pl r.s, r.s + d.pl⟩
        else reject d i 3
      else reject d i 3
    else reject d i (if r.s = r.c then (3 : Word) else 1).toNat
  else reject d i (validateSum r 3)

def decision (n : Lengths) (d : Totals) (i : Word) (r : Row) : Option Adaptive.Stop :=
  if byte r.k = 1 then transfer n d i r
  else if low32 (byte r.k) = 0 then charge n d i r
  else reject d i (validateSum r 6)

/-- Reducing the instruction decoder and all branches yields the
candidate transition, with no premises on overflow or row contents. -/
theorem lifted (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    checked n s d i r = decision n d i r := by
  rfl

#print axioms lifted
end NiuePay.A64.Residual.Checked
