import ResidualAgreement

/-!
Checked-path data execution from instruction 84 to either the backedge
or the common epilogue at 976. The typed indexed loads and the private
frame are projections. Address validity, register allocation at the cut,
descriptor stability, the physical spill area and restoration of the
callee-save registers are separate obligations. W operations here only
read zero-extended bytes, their masked values or single-bit results.
-/
namespace NiuePay.A64.Residual.Checked
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

-- A decidable comparison is retained as the actual proposition so the
-- reduction theorem can expose every branch without decidability casts.
structure Flag where
  value : Prop
  test : Decidable value

instance (f : Flag) : Decidable f.value := f.test

def flagOf (p : Prop) [h : Decidable p] : Flag := ⟨p, h⟩

structure CPU where
  x : Bank
  stack : Bank
  out : Bank
  z : Flag
  c : Flag

def CPU.write (a : CPU) (d : Nat) (v : Word) := {a with x := put a.x d v}

def initial (n : Lengths) (d : Totals) (i : Word) : CPU :=
  ⟨fun
    | 2 => d.wl
    | 3 => d.sh
    | 6 => d.wh
    | 8 => i
    | 9 => d.qh
    | 10 => d.ql
    | 12 => d.pl
    | 14 => d.ph
    | 15 => d.p
    | 19 => n.kind
    | 27 => d.sl
    | 30 => d.m
    | _ => 0,
   fun
    | 46 => d.ch
    | 47 => d.cl
    | _ => 0,
   fun _ => 0, flagOf False, flagOf False⟩

def liveTotals (a : CPU) : Totals :=
  ⟨a.x 30, a.x 3, a.x 27, a.stack 46, a.stack 47, a.x 6, a.x 2,
    a.x 15, a.x 9, a.x 10, a.x 14, a.x 12⟩

/-- ADCS is only used with XZR as the second addend. In that case
the outgoing carry is set precisely for carry-in and a full high word. -/
def update (r : Row) (a : CPU) (w : Nat) : Option CPU := do
  let d := w % 32
  let j := w / 32 % 32
  let k := w / 65536 % 32
  let op := w &&& 0xffe0fc00
  let imm := w / 1024 % 4096
  let u := a.x j
  let v := a.x k
  if op = 0xf8607800 || op = 0x38606800 then
    guard (k = 8)
    return a.write d (← input r (op == 0x38606800) j)
  if w &&& 0xffc003e0 = 0xf94003e0 then return a.write d (a.stack imm)
  let off := w / 32768 % 128
  let e := w / 1024 % 32
  if w &&& 0xffe003e0 = 0xa94003e0 then
    return (a.write d (a.stack off)).write e (a.stack (off+1))
  if w &&& 0xffe003e0 = 0xa90003e0 then
    return {a with stack := put (put a.stack off (a.x d)) (off+1) (a.x e)}
  if w &&& 0xffe003e0 = 0xa9000000 then
    return {a with out := put (put a.out off (a.x d)) (off+1) (a.x e)}
  if w &&& 0xffc003e0 = 0xf9000000 then return {a with out := put a.out imm (a.x d)}
  if w &&& 0x7fe00000 = 0x52800000 then return a.write d (BitVec.ofNat 64 (w / 32 % 65536))
  if op = 0xaa000000 && j = 31 then return a.write d v
  if w &&& 0xffc00000 = 0x91000000 then return a.write d (u + BitVec.ofNat 64 imm)
  if op = 0x8b000000 then return a.write d (u + v)
  if op = 0xab000000 then
    let t := if d = 31 then a else a.write d (u + v)
    return {t with z := flagOf (u + v = 0), c := flagOf (¬u.toNat + v.toNat < 2^64)}
  if op = 0xba000000 && k = 31 then
    let high := u + if a.c.value then 1 else 0
    return {(a.write d high) with z := flagOf (high = 0), c := flagOf (a.c.value ∧ u = top)}
  if op = 0xeb000000 then
    let t := if d = 31 then a else a.write d (u - v)
    return {t with z := flagOf (u = v), c := flagOf (v ≤ u)}
  if w &&& 0xffc0001f = 0xb100001f then
    let m := BitVec.ofNat 64 imm
    return {a with z := flagOf (u + m = 0), c := flagOf (¬u.toNat + m.toNat < 2^64)}
  if w &&& 0xffc0001f = 0x7100001f then
    let m := BitVec.ofNat 64 imm
    return {a with z := flagOf (u = m), c := flagOf (m ≤ u)}
  if w &&& 0xffe0fc1f = 0x7a400800 then
    let m := BitVec.ofNat 64 k
    return {a with z := flagOf (a.z.value ∧ u = m), c := flagOf (a.z.value ∧ m ≤ u)}
  if w &&& 0xffff0000 = 0x12000000 && imm < 31 then
    return a.write d (BitVec.ofNat 64 (u.toNat % 2^(imm+1)))
  if w &&& 0xffffffe0 = 0x1a9f37e0 then return a.write d (if a.c.value then 1 else 0)
  if w &&& 0xfffffc1f = 0x7200001f then
    return {a with z := flagOf (u.toNat % 2 = 0), c := flagOf False}
  if op = 0x9a800400 && k = 31 then return a.write d (if a.z.value then u else 1)
  if op = 0x9a801000 then return a.write d (if a.z.value then v else u)
  if op = 0x9a801400 && j = k then return a.write d (u + if a.z.value then 1 else 0)
  none

def target (pc encoded width : Nat) : Nat :=
  if encoded < 2^(width-1) then pc + encoded else pc + encoded - 2^width

abbrev Next := Nat → CPU → Option Adaptive.Stop

def jump (next : Next) (pc w : Nat) (a : CPU) : Option Adaptive.Stop :=
  let to := target pc (w / 32 % 524288) 19
  let v := a.x (w%32)
  if w >>> 26 = 5 then next (target pc (w % 67108864) 26) a
  else if w &&& 0xff00001f = 0x54000000 then
    if a.z.value then next to a else next (pc+1) a
  else if w &&& 0xff00001f = 0x54000001 then
    if a.z.value then next (pc+1) a else next to a
  else if w &&& 0xff00001f = 0x54000003 then
    if a.c.value then next (pc+1) a else next to a
  else if w &&& 0x7f000000 = 0x35000000 then
    if cbOperand w v = 0 then next (pc+1) a else next to a
  else if w &&& 0xff000000 = 0xb4000000 then
    if cbOperand w v = 0 then next to a else next (pc+1) a
  else if w &&& 0xfff80000 = 0x37000000 then
    if v.toNat % 2 = 1 then next (target pc (w / 32 % 16384) 14) a else next (pc+1) a
  else none

def backedge (a : CPU) : Option Adaptive.Stop :=
  some (.loop .checked (a.x 8) (liveTotals a))

def finish (a : CPU) : Option Adaptive.Stop :=
  some (.done ⟨ledger a.out, a.x 8, (a.x 1).toNat⟩)

end NiuePay.A64.Residual.Checked
