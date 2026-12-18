import ResidualMachine

namespace NiuePay.A64.Residual
open NiuePay.Batch NiuePay.Batch.DeltaLedger Adaptive Deferred
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768
set_option autoImplicit false

def written (s d : Totals) (count : Word) : Totals :=
  { d with
    m := count,
    sh := d.wh + d.sh + d.ch + bit d.cl d.wl + bit (d.cl + d.wl) d.sl,
    sl := d.cl + d.wl + d.sl,
    ch := d.ch + s.ch + bit d.cl s.cl, cl := d.cl + s.cl,
    wh := d.wh + s.wh + bit d.wl s.wl, wl := d.wl + s.wl }

def creditWords (d : Totals) (r : Row) (paid : Word) : Totals :=
  let held := r.c - paid
  { d with
    p := d.p + byte r.k,
    qh := d.qh + bit r.n d.ql, ql := r.n + d.ql,
    ph := d.ph + bit paid d.pl, pl := paid + d.pl,
    ch := d.ch + bit held d.cl, cl := held + d.cl,
    wh := d.wh + bit r.w d.wl, wl := r.w + d.wl }

def flag (f : BitVec 8) (m : Nat) : Word :=
  BitVec.ofNat 64 ((byte f).toNat % m)

def rejected (r : Row) : Word :=
  let bad : Word := if (flag r.f 16 == 11 && r.w == 0) then 0 else 1
  let unpaid := if !(r.n == 0) then bad else 1
  let pay := if (r.ac == r.n && r.af == r.c) then unpaid else 1
  let nonzero : Word := if r.n == 0 then 0 else 1
  let maint := if flag r.f 8 == 4 then nonzero else 1
  if byte r.k == 1 then pay else maint

def tree (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Option Adaptive.Stop :=
  let refused := fun (rc : Word) =>
    some (Adaptive.Stop.done ⟨written s d (s.p + d.m - d.p + i), i, rc.toNat⟩)
  let payment := byte r.k == 1
  if ((if r.c ≤ r.s then (1 : Word) else 0) == 1 && r.s - r.c == r.w) then
    if ((if 1 ≤ byte r.k then (1 : Word) else 0) == 1 && !payment) then refused 6
    else if (rejected r).toNat % 2 = 1 then refused (2 + if payment then 1 else 0)
    else
      let a := creditWords d r (if payment then r.c else 0)
      if n.kind == i + 1 then
        some (.done ⟨written s a (s.p + d.m + n.kind - a.p), n.kind, 0⟩)
      else some (.loop .mixed (i+1) a)
  else refused 1

theorem lifted (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    run n s d i r = tree n s d i r := by
  rfl

end NiuePay.A64.Residual
#print axioms NiuePay.A64.Residual.lifted
