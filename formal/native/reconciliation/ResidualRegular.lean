import ResidualRegularCode

/-!
Word 761 is the regular loop head. Each successful route jumps back
through 758, which tests for the final publication. The payment route
tests equality before the assessment loads. Its two refusal edges enter
the reason calculation with both fee registers live. The common ledger
stores and terminal projections are shared with the mixed cut.
-/
namespace NiuePay.A64.Residual.Regular
open NiuePay.Batch Adaptive
set_option maxHeartbeats 24000000
set_option maxRecDepth 32768
set_option autoImplicit false

-- The W operands of conditional compares come from a byte load
-- or a mask on that byte. No high register bits enter those operations.
def step (fr : Bank) (r : Row) (s : State) (w : Nat) : Option State := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let op := w &&& 0xffe0fc00
  let u := s.x a
  if (op = 0x7a400800 || op = 0x7a401800 || op = 0xfa400800) && (d = 0 || d = 4) then
    let rhs := BitVec.ofNat 64 b
    let cond := if op = 0x7a401800 then !s.zero else s.zero
    -- NZCV #4 sets Z when the guard fails. Both fallbacks clear C.
    let z := if d = 4 then !cond || u == rhs else cond && u == rhs
    return {s with zero := z, carry := if cond && decide (rhs ≤ u) then 1 else 0}
  if op = 0x9a800400 && b = 31 then return s.write d (if s.zero then u else 1)
  if op = 0x9a803000 then return s.write d (if s.carry == 0 then u else s.x b)
  stepWord fr r s w

def execute (fr : Bank) (r : Row) : List Nat → State → Option State
  | [], t => some t
  | w :: ws, t => (step fr r t w).bind (execute fr r ws)

def branch (fr : Bank) (r : Row) (pc : Nat) (ws : List Nat) (target : Nat)
    (yes no : Cont) (s : State) : Option Stop := do
  let t ← execute fr r ws.dropLast s
  let w ← ws.getLast?
  let delta := w / 32 % 524288
  guard (pc + ws.length - 1 + delta = target + if delta < 262144 then 0 else 524288)
  if w &&& 0xff00001f = 0x54000000 then
    if t.zero then yes t else no t
  else if w &&& 0xff00001f = 0x54000001 then
    if t.zero then no t else yes t
  else if w &&& 0xff00001f = 0x54000002 then
    if t.carry == 1 then yes t else no t
  else if w &&& 0xff000000 = 0x35000000 then
    if cbOperand w (t.x (w%32)) == 0 then no t else yes t
  else none

def jump (fr : Bank) (r : Row) (pc : Nat) (ws : List Nat) (target : Nat)
    (next : Cont) (s : State) : Option Stop := do
  let w ← ws.getLast?
  let delta := w % 67108864
  guard (w >>> 26 = 5)
  guard (pc + ws.length - 1 + delta = target + if delta < 33554432 then 0 else 67108864)
  next (← execute fr r ws.dropLast s)

def regular (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Option Stop :=
  let fr := frame s d
  let br := branch fr r
  let j := jump fr r
  let save : Cont := fun a => do
    let t ← block fr r stores a
    return .done ⟨ledger t.out, t.x 8, (t.x 1).toNat⟩
  let refuse := go fr r 908 failure 972 save
  let again : Cont := fun a => some (.loop .regular (a.x 8) (live d a.x))
  let next := br 758 bump 853 (go fr r 853 success 972 save) again
  let bad := j 888 refuseReason 908 refuse
  let unknownKind := j 878 unknownReason 888 bad
  let noMaint : Cont := fun a => (execute fr r maintReason a).bind bad
  let maint := br 770 maintCheck 884 noMaint (j 777 maintCredit 758 next)
  let other := br 769 kindZero 878 unknownKind maint
  let noPay := j 895 payReason 908 refuse
  let unequal := br 891 lessFees 895 noPay (go fr r 892 invalid 908 refuse)
  let restoreFee : Cont := fun a => (execute fr r restore a).bind noPay
  let pay := br 784 payCheck 894 restoreFee (j 793 payCredit 758 next)
  let payment := br 782 equalFees 891 unequal pay
  br 761 load 782 payment other (start n s d i)

def heldWords (d : Totals) (r : Row) : Totals :=
  {d with ch := d.ch + bit r.c d.cl, cl := r.c + d.cl,
          wh := d.wh + bit r.w d.wl, wl := r.w + d.wl}

-- The credit instruction at PC 796 selects X1 (collected) or X4
-- (scheduled) after PC 782 has compared them. Keep the actual operand
-- for the comparison, carry, low addition and refusal subtraction.
def fee (r : Row) : Word :=
  if payCredit[3]? = some 0xab0c002c then r.c else r.s

def paidWords (d : Totals) (r : Row) : Totals :=
  {d with p := d.p + 1,
          qh := d.qh + bit r.n d.ql, ql := r.n + d.ql,
          ph := d.ph + bit (fee r) d.pl, pl := fee r + d.pl}

def goodMaint (r : Row) : Bool :=
  (if r.n == 0 && flag r.f 8 == 4 && decide (r.c ≤ r.s) then (1 : Word) else 0) == 1 &&
    r.s - r.c == r.w

def goodPay (r : Row) : Bool :=
  !(!(r.ac == r.n && r.af == fee r && r.w == 0) || r.n == 0) && flag r.f 16 == 11

def finish (n : Lengths) (s a : Totals) (i : Word) : Option Stop :=
  if n.kind == i + 1 then
    some (.done ⟨written s a (s.p + a.m + n.kind - a.p), n.kind, 0⟩)
  else some (.loop .regular (i+1) a)

def reject (s d : Totals) (i rc : Word) : Option Stop :=
  some (.done ⟨written s d (s.p + d.m - d.p + i), i, rc.toNat⟩)

def decision (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Option Stop :=
  let fail := reject s d i
  let hs : Word := if r.c ≤ r.s then 1 else 0
  let bal := r.s - r.c == r.w
  if byte r.k == 1 then
    if r.s == r.c then
      if goodPay r then finish n s (paidWords d r) i
      else fail (if fee r - fee r == r.w then 3 else 1)
    else if hs == 1 then fail (if bal then 3 else 1) else fail 1
  else if low32 (byte r.k) == 0 then
    if goodMaint r then finish n s (heldWords d r) i
    else fail (if hs == 0 then 1 else 1 + if bal then 1 else 0)
  else fail (if hs == 0 then 1 else if bal then 6 else 1)

theorem regularLifted (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    regular n s d i r = decision n s d i r := by
  rfl

#print axioms regularLifted
end NiuePay.A64.Residual.Regular
