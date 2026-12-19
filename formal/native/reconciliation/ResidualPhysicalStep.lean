import ResidualPhysical

/-! Memory and moves have one interpretation throughout the linked function.
The scalar ALU uses the flag representations of the three earlier interpreters.
Only arithmetic encodings are delegated, with empty memory banks. -/
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxRecDepth 32768

def alu (ctx : Context) (s : CPU) (w : Nat) : Option CPU := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let group := w &&& 0xffe00000
  let cc := group == 0xfa400000 || group == 0x7a400000
  let single := [0xd3400000,0xb1400000,0xf1000000,0x71000000,0x12000000,
                 0x72000000,0xb1000000,0x91000000].contains group
  guard (single || cc || [0xaa200000,0xeb000000,0xab000000,0xba000000,
    0x1a800000,0xcb000000,0x9a800000,0x8b000000,0x9a000000].contains group)
  guard ((s.x a).numeric)
  guard (single || (cc && w &&& 2048 != 0) || (s.x b).numeric)
  guard (cc || d != 18)
  guard (d != 31 || [0xeb000000,0xb1400000,0xf1000000,0xb1000000,
    0x71000000,0xab000000,0x72000000].contains group)
  let x := s.bank ctx
  let write := fun (t : CPU) (b : Bank) =>
    if cc || d == 31 then t else t.write d (.scalar (b d))
  let empty : Bank := fun _ => 0
  match ctx.mode with
  | .entry =>
    let u ← Entry.step ctx.n ⟨x,empty,empty,s.test,s.carry⟩ w
    return write {s with test := u.test, carry := u.carry} u.x
  | .checked =>
    let u ← Checked.update ctx.row ⟨x,empty,empty,s.z,s.c⟩ w
    return write {s with z := u.z, c := u.c} u.x
  | .fast =>
    let u ← Regular.step empty ctx.row ⟨x,empty,s.zero,s.carry⟩ w
    return write {s with zero := u.zero, carry := u.carry} u.x

def step (ctx : Context) (s : CPU) (w : Nat) : Option CPU := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let imm := w / 1024 % 4096
  let op := w &&& 0xffc00000
  if w = 0xd10603ff then
    guard (s.sp = 48)
    return {s with sp := 0}
  if w = 0x910603ff then
    guard (s.sp = 0)
    return {s with sp := 48}
  if w &&& 0xffe0ffe0 = 0xaa0003e0 then
    guard (d < 31 ∧ d ≠ 18 ∧ b ≠ 18)
    guard (!(s.x b == .dead))
    return s.write d (s.x b)
  if w &&& 0x7fe00000 = 0x52800000 then
    guard (d < 31 ∧ d ≠ 18)
    return s.write d (.scalar (BitVec.ofNat 64 (w / 32 % 65536)))
  if op = 0xf9400000 || op = 0xf9000000 then
    return ← access s a imm d (op == 0xf9400000) false
  if [0x6d000000,0x6d400000,0x6d800000,0x6cc00000,0xa9000000,0xa9400000].contains op then
    return ← transfer s w
  let indexed := w &&& 0xffe0fc00
  if indexed = 0x38606800 || indexed = 0xf8607800 then
    guard (d < 31 ∧ d ≠ 18)
    return ← indirect ctx s a b d (indexed == 0x38606800)
  alu ctx s w

abbrev Next := CPU → Option Stop

-- A displacement is checked against its target without natural subtraction.
-- The fallthrough continuation is always the next sequential block.
def jump (ctx : Context) (s : CPU) (pc w dst : Nat) (yes no : Next) : Option Stop := do
  if w >>> 26 = 5 then
    let delta := w % 67108864
    guard (pc + delta = dst + if delta < 33554432 then 0 else 67108864)
    yes s
  else
    let reg := w % 32
    let v := s.bank ctx reg
    if w &&& 0xfff80000 = 0x37000000 then
      let delta := w / 32 % 16384
      guard (pc + delta = dst + if delta < 8192 then 0 else 16384)
      guard ((s.x reg).numeric)
      if v.toNat % 2 = 1 then yes s else no s
    else
      let delta := w / 32 % 524288
      guard (pc + delta = dst + if delta < 262144 then 0 else 524288)
      if w &&& 0x7e000000 = 0x34000000 then
        guard ((s.x reg).numeric)
        let v := cbOperand w v
        let nz := w &&& 0x01000000 != 0
        let eq := if nz then no else yes
        let ne := if nz then yes else no
        match ctx.mode with
        | .fast => if v == 0 then eq s else ne s
        | _ => if v = 0 then eq s else ne s
      else
        guard (w &&& 0xff000010 = 0x54000000)
        match ctx.mode with
        | .entry =>
          match w % 16, s.test with
          | 1, .cmp a b => if a = b then no s else yes s
          | 8, .cmp a b => if b < a then yes s else no s
          | 2, .cmp a b => if b.toNat ≤ a.toNat then yes s else no s
          | 2, .cmn a b => if b.toNat + a.toNat < 2^64 then no s else yes s
          | _, _ => none
        | .checked =>
          match w % 16 with
          | 0 => if s.z.value then yes s else no s
          | 1 => if s.z.value then no s else yes s
          | 3 => if s.c.value then no s else yes s
          | _ => none
        | .fast =>
          match w % 16 with
          | 0 => if s.zero then yes s else no s
          | 1 => if s.zero then no s else yes s
          | 2 => if s.carry == 1 then yes s else no s
          | 8 => if s.carry == 1 && !s.zero then yes s else no s
          | _ => none

end NiuePay.A64.Residual.Physical
