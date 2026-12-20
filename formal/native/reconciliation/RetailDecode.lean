import Std

/-! Executable semantics of the words at the 971 pinned retail sites.
All operands are extracted from the loaded instruction. This file uses
neither the PC schedule nor a table of expected results. The outer
verifier must restrict dispatch to the audited site/word pairs. A
successful effect lists explicit writes, including idempotent ones.
Registers 0..30 are X, 31 is SP, 32 is the four-bit NZCV, and 33..64
are Q. A transfer is one contiguous range of little-endian bytes. -/
namespace NiuePay.RetailDecode
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Registers := Nat → Nat
abbrev Memory := Nat → Option Nat
def mask (n : Nat) := (1 <<< n) - 1
def cut (x n : Nat) := x &&& mask n
def field (x pos bits : Nat) := cut (x >>> pos) bits
def signed (x n : Nat) := if x.testBit (n-1) then x + 2^64 - 2^n else x
def xreg (r : Registers) (i : Nat) := if i = 31 then 0 else r i
def vec (r : Registers) (i : Nat) := r (33+i)
def putX (i x : Nat) : List (Nat × Nat) := if i = 31 then [] else [(i,cut x 64)]
def putV (i x : Nat) : List (Nat × Nat) := [(33+i,cut x 128)]

structure Transfer where
  store : Bool
  address : Nat
  bytes : Nat
  value : Nat
  unitBytes : Nat
  deriving DecidableEq, Repr

def addressOffset (t : Transfer) (i : Nat) :=
  if t.store then i else i/t.unitBytes*t.unitBytes + (t.unitBytes-1 - i%t.unitBytes)

structure Effect where
  next : Nat
  writes : List (Nat × Nat) := []
  data : Option Transfer := none
  deriving DecidableEq, Repr

def updated (updates : List (Nat × Nat)) (r : Registers) (i : Nat) : Nat :=
  (updates.lookup i).getD (r i)

def condition (f p : Nat) : Option Bool :=
  let z := f.testBit 2
  let c := f.testBit 1
  match p with
  | 0 => some z
  | 1 => some (!z)
  | 2 => some c
  | 3 => some (!c)
  | 8 => some (c && !z)
  | 9 => some (!c || z)
  | _ => none

def nz (bits n : Nat) : Nat :=
  (if n.testBit (bits-1) then 8 else 0) + if n = 0 then 4 else 0

/-- Subtraction uses the complemented second operand and carry-in. -/
def arithmetic (bits x y carry : Nat) (minus : Bool) : Nat × Nat :=
  let a := cut x bits
  let b := if minus then mask bits - cut y bits else cut y bits
  let sum := a + b + carry
  let n := cut sum bits
  let overflow := (a.testBit (bits-1) == b.testBit (bits-1)) &&
    (a.testBit (bits-1) != n.testBit (bits-1))
  (n,nz bits n + (if sum.testBit bits then 2 else 0) + (if overflow then 1 else 0))

def transfer (r : Registers) (mem : Memory) (pc w : Nat) : Option Effect := do
  let op := w >>> 22
  let d := cut w 5
  let n := field w 5 5
  let t := field w 10 5
  let m := field w 16 5
  let store := !(w.testBit 22)
  let pair := [0x2a4,0x2a5,0x1b3,0x1b4,0x1b5,0x1b6,0x2b4,0x2b5].contains op
  let simd := w.testBit 26
  let size := if op == 0xe0 || op == 0xe1 then 1 else
    if op == 0x2b4 || op == 0x2b5 then 16 else 8
  let width := if pair then size*2 else size
  let delta ← if pair then some (signed (field w 15 7) 7 * size)
    else if op == 0x3e4 || op == 0x3e5 then some (field w 10 12 * size)
    else if [0x38606800,0xf8607800,0xfc606800].contains (w &&& 0xffe0fc00) then
      some (xreg r m * (if w.testBit 12 then size else 1))
    else if [0xe0,0x3e0,0x3e1].contains op && field w 10 2 == 0 then
      some (signed (field w 12 9) 9)
    else none
  let adjusted := cut (r n + delta) 64
  let base := if op == 0x1b3 then r n else adjusted
  guard (base + width ≤ 2^64)
  let wb := if op == 0x1b3 || op == 0x1b6 then [(n,adjusted)] else []
  let readReg := if simd then vec r else xreg r
  let writeReg := if simd then putV else putX
  let bits := size*8
  let unit := if pair && !simd && base % 16 == 0 then 16
    else if base % 16 + min 8 size > 16 then 1 else min 8 size
  let v ← if store then
      some (cut (readReg d) bits + if pair then cut (readReg t) bits <<< bits else 0)
    else (List.range width).foldlM (fun accum i => do
      let byte ← mem (base+i)
      guard (byte < 256)
      return accum + (byte <<< (8*i))) 0
  let dst := if store then [] else writeReg d (cut v bits) ++
    if pair then writeReg t (v >>> bits) else []
  return ⟨cut (pc+4) 64,wb ++ dst,some ⟨store,base,width,v,unit⟩⟩

def branch (r : Registers) (pc w : Nat) : Option Effect := do
  let kind := w >>> 24
  let next := cut (pc+4) 64
  let dest := fun bits => cut (pc + signed (field w 5 bits) bits * 4) 64
  let d := cut w 5
  let x := xreg r d
  if w == 0xd65f03c0 then return ⟨r 30,[],none⟩
  if w >>> 26 == 5 || w >>> 26 == 37 then
    return ⟨cut (pc + signed (cut w 26) 26 * 4) 64,
      if w.testBit 31 then [(30,next)] else [],none⟩
  if kind == 0x54 then
    let take ← condition (r 32) d
    return ⟨if take then dest 19 else next,[],none⟩
  if kind == 0x37 then
    return ⟨if x.testBit (field w 19 5) then dest 14 else next,[],none⟩
  guard ([0x35,0xb4,0xb5].contains kind)
  let zero := cut x (if w.testBit 31 then 64 else 32) == 0
  return ⟨if zero != w.testBit 24 then dest 19 else next,[],none⟩

def scalar (r : Registers) (w : Nat) : Option (List (Nat × Nat)) := do
  let d := cut w 5
  let n := field w 5 5
  let m := field w 16 5
  let a := xreg r n
  let b := xreg r m
  let f := r 32
  let bits := if w.testBit 31 then 64 else 32
  let flags := w.testBit 29
  let sub := w.testBit 30
  let carry := field f 1 1
  let key := w &&& 0xffe0fc00
  let op := w >>> 24
  if [0x91,0xd1,0xb1,0xf1,0x71].contains op then
    let y := field w 10 12 <<< (if w.testBit 22 then 12 else 0)
    let z := arithmetic bits (r n) y sub.toNat sub
    return if flags then (32,z.2) :: putX d z.1 else [(d,z.1)]
  if [0x8b000000,0xab000000,0xcb000000,0xeb000000,
      0x9a000000,0xba000000,0xfa000000].contains key then
    let z := arithmetic bits a b (if w.testBit 24 then sub.toNat else carry) sub
    return if flags then (32,z.2) :: putX d z.1 else putX d z.1
  if [0x9a803400,0x1a803400].contains key then
    let yes ← condition f (field w 12 4)
    return putX d (cut (if yes then a else b+1) bits)
  if [0xfa400000,0xfa402000,0xfa400800,0x7a400800,0x7a401800].contains key then
    let yes ← condition f (field w 12 4)
    let z := arithmetic bits a (if w.testBit 11 then m else b) 1 true
    return [(32,if yes then z.2 else cut w 4)]
  if [0x52,0xd2,0x72].contains op && w.testBit 23 then
    let sh := field w 21 2 * 16
    let fieldMask := 0xffff <<< sh
    let old := if op == 0x72 then xreg r d &&& (mask bits - fieldMask) else 0
    return putX d (cut (old ||| (field w 5 16 <<< sh)) bits)
  if [0x12,0x32,0x72].contains op && !(w.testBit 23) then
    let ones := mask (field w 10 6 + 1)
    let rot := field w 16 6
    guard (rot < 32 && ones < 2^32)
    let imm := cut ((ones >>> rot) ||| (ones <<< (32-rot))) 32
    let v := if op == 0x32 then cut (a ||| imm) 32 else a &&& imm
    -- For logical immediates bits 30:29 select the operation. Bit 29
    -- alone also matches ORR (including MOV from WZR). Only ANDS sets NZCV.
    return if op == 0x72 then (32,nz 32 v) :: putX d v else putX d v
  if key == 0xaa000000 || key == 0x2a000000 then return putX d (cut (a ||| b) bits)
  if key == 0xaa200000 then return putX d (a ||| (mask 64 - b))
  if w &&& 0xfffffc00 == 0xd37df000 then return putX d (a <<< 3)
  if w &&& 0xfffffc00 == 0xd350fc00 then return putX d (a >>> 16)
  none

def lanes (count width : Nat) (fn : Nat → Nat) : Nat :=
  (List.range count).foldl (fun acc j => acc ||| (cut (fn j) width <<< (j*width))) 0

def simd (r : Registers) (w : Nat) : Option (List (Nat × Nat)) := do
  let d := cut w 5
  let x := vec r (field w 5 5)
  let y := vec r (field w 16 5)
  let high := w.testBit 30
  let size := if high then 128 else 64
  let key := w &&& 0xffe0fc00
  let unary := w &&& 0xfffffc00
  let out := fun v => putV d (cut v size)
  if unary == 0x4e183c00 then return putX d (x >>> 64)
  if unary == 0x0e013c00 then return putX d (cut x 8)
  if unary == 0x9e660000 then return putX d x
  if unary == 0x1e260000 then return putX d (cut x 32)
  if w &&& 0xffffffe0 == 0x6f00e400 then return out 0
  if w &&& 0xfff8fc00 == 0x0f00e400 then
    let byte := field w 16 3 * 32 + field w 5 5
    return out (lanes 8 8 (fun _ => byte))
  if unary == 0x5ef1b800 then return putV d (cut (x + (x >>> 64)) 64)
  if unary == 0x2e303800 then
    return putV d ((List.range 8).map (fun j => field x (8*j) 8)).sum
  if unary == 0x2e30a800 || unary == 0x6e30a800 then
    return putV d ((List.range (size/8)).foldl (fun a j => max a (field x (8*j) 8)) 0)
  if [0x2f08a400,0x2f10a400,0x6f10a400].contains unary then
    let width := field w 16 5
    return putV d (lanes (64/width) (width*2) (fun j =>
      field x ((if high then 64 else 0)+j*width) width))
  if key == 0x2ea01000 || key == 0x6ea01000 then
    return putV d (lanes 2 64 (fun j =>
      field x (64*j) 64 + field y ((if high then 64 else 0)+32*j) 32))
  if key == 0x4ee08400 || key == 0x6ee08400 then
    return out (lanes 2 64 (fun j =>
      let a := field x (64*j) 64
      let b := field y (64*j) 64
      if w.testBit 29 then a + 2^64 - b else a+b))
  if key == 0x4ee08c00 || key == 0x6ee03400 || unary == 0x4ee09800 then
    return out (lanes 2 64 (fun j =>
      let a := field x (64*j) 64
      let b := field y (64*j) 64
      let ok := if key == 0x4ee08c00 then a &&& b != 0 else
        if key == 0x6ee03400 then decide (a > b) else a == 0
      if ok then mask 64 else 0))
  if key == 0x0e208400 || key == 0x2e208c00 then
    return out (lanes 8 8 (fun j =>
      let a := field x (8*j) 8
      let b := field y (8*j) 8
      if key == 0x0e208400 then a+b else if a == b then 255 else 0))
  if key == 0x0e201c00 || key == 0x4e201c00 then return out (x &&& y)
  if key == 0x0ea01c00 || key == 0x4ea01c00 then return out (x ||| y)
  if key == 0x2e201c00 || key == 0x6e201c00 then return out (x ^^^ y)
  if key == 0x4e601c00 then return out (x &&& (mask 128 - y))
  if key == 0x2e601c00 then
    let z := vec r d
    return out ((x &&& z) ||| (y &&& (mask 128 - z)))
  none

def execute (r : Registers) (mem : Memory) (pc w : Nat) : Option Effect := do
  if w &&& 0x0a000000 == 0x08000000 then return ← transfer r mem pc w
  if w &&& 0x1c000000 == 0x14000000 then return ← branch r pc w
  let writes ← if w &&& 0x0e000000 == 0x0e000000 then simd r w else scalar r w
  return ⟨cut (pc+4) 64,writes,none⟩

end NiuePay.RetailDecode
