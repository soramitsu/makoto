import RetailDecode

namespace NiuePay.Trajectory
open RetailDecode
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

abbrev Reader := Nat → Nat → Nat → Nat × Bool
structure Reg where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
  r6 : Nat
  r7 : Nat
  r8 : Nat
  r9 : Nat
  r10 : Nat
  r11 : Nat
  r12 : Nat
  r13 : Nat
  r14 : Nat
  r15 : Nat
  r16 : Nat
  r17 : Nat
  r18 : Nat
  r19 : Nat
  r20 : Nat
  r21 : Nat
  r22 : Nat
  r23 : Nat
  r24 : Nat
  r25 : Nat
  r26 : Nat
  r27 : Nat
  r28 : Nat
  r29 : Nat
  r30 : Nat
  r31 : Nat
  r32 : Nat
  r33 : Nat
  r34 : Nat
  r35 : Nat
  r36 : Nat
  r37 : Nat
  r38 : Nat
  r39 : Nat
  r40 : Nat
  r41 : Nat
  r42 : Nat
  r43 : Nat
  r44 : Nat
  r45 : Nat
  r46 : Nat
  r47 : Nat
  r48 : Nat
  r49 : Nat
  r50 : Nat
  r51 : Nat
  r52 : Nat
  r53 : Nat
  r54 : Nat
  r55 : Nat
  r56 : Nat
  r57 : Nat
  r58 : Nat
  r59 : Nat
  r60 : Nat
  r61 : Nat
  r62 : Nat
  r63 : Nat
  r64 : Nat
  deriving DecidableEq

def inflate (r : Reg) : Registers := fun i =>
  [r.r0,r.r1,r.r2,r.r3,r.r4,r.r5,r.r6,r.r7,r.r8,r.r9,r.r10,r.r11,r.r12,r.r13,r.r14,r.r15,r.r16,r.r17,r.r18,r.r19,r.r20,r.r21,r.r22,r.r23,r.r24,r.r25,r.r26,r.r27,r.r28,r.r29,r.r30,r.r31,r.r32,r.r33,r.r34,r.r35,r.r36,r.r37,r.r38,r.r39,r.r40,r.r41,r.r42,r.r43,r.r44,r.r45,r.r46,r.r47,r.r48,r.r49,r.r50,r.r51,r.r52,r.r53,r.r54,r.r55,r.r56,r.r57,r.r58,r.r59,r.r60,r.r61,r.r62,r.r63,r.r64][i]?.getD 0

def flatten (r : Registers) : Reg := ⟨r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8,r 9,r 10,r 11,r 12,r 13,r 14,r 15,r 16,r 17,r 18,r 19,r 20,r 21,r 22,r 23,r 24,r 25,r 26,r 27,r 28,r 29,r 30,r 31,r 32,r 33,r 34,r 35,r 36,r 37,r 38,r 39,r 40,r 41,r 42,r 43,r 44,r 45,r 46,r 47,r 48,r 49,r 50,r 51,r 52,r 53,r 54,r 55,r 56,r 57,r 58,r 59,r 60,r 61,r 62,r 63,r 64⟩

structure Frame where
  pc : Nat
  regs : Reg
  stack : Nat
  ok : Bool
  deriving DecidableEq

structure Work where
  pc : Nat
  regs : Registers
  stack : Nat
  ok : Bool

def beginBlock (s : Frame) : Work := ⟨s.pc,inflate s.regs,s.stack,s.ok⟩
def endBlock (s : Work) : Frame := ⟨s.pc,flatten s.regs,s.stack,s.ok⟩

def base := 0x30ffff000
def write (stack offset len value : Nat) :=
  let hi := 8*(offset+len)
  (stack % 2^(8*offset)) ||| ((value % 2^(8*len)) <<< (8*offset)) ||| ((stack >>> hi) <<< hi)

def storeOK (addr n : Nat) := decide (base ≤ addr ∧ addr+n ≤ base+4096)
def applyWrites (r : Registers) (ws : List (Nat × Nat)) : Registers :=
  fun i => if i < 65 then updated ws r i else 0

def move (fetch : Reader) (s : Work) (pc w : Nat) : Option Work := do
  let r := s.regs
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
  let adjusted := cut (delta + r n) 64
  let base := if op == 0x1b3 then r n else adjusted
  let wb := if op == 0x1b3 || op == 0x1b6 then [(n,adjusted)] else []
  let readReg := if simd then vec r else xreg r
  let writeReg := if simd then putV else putX
  let bits := size*8
  let loaded := fetch s.stack base width
  let v := if store then
      cut (readReg d) bits + if pair then cut (readReg t) bits <<< bits else 0
    else loaded.1
  let dst := if store then [] else writeReg d (cut v bits) ++
    if pair then writeReg t (v >>> bits) else []
  let stack := if store then write s.stack (base - Trajectory.base) width v else s.stack
  let ok := if store then storeOK base width else loaded.2
  return ⟨cut (pc+4) 64,applyWrites r (wb ++ dst),stack,ok && s.ok⟩

def pad (x : Nat) := 2^64 + x

private theorem padEq (x : Nat) : pad x = x + 2^64 := Nat.add_comm _ _

def laneStep (r : Registers) (w : Nat) : Option (List (Nat × Nat)) := do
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
      if w.testBit 29 then pad a - b else a+b))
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

def dispatch (r : Registers) (mem : Memory) (pc w : Nat) : Option Effect := do
  if w &&& 0x0a000000 == 0x08000000 then return ← transfer r mem pc w
  if w &&& 0x1c000000 == 0x14000000 then return ← branch r pc w
  let writes ← if w &&& 0x0e000000 == 0x0e000000 then laneStep r w else scalar r w
  return ⟨cut (pc+4) 64,writes,none⟩


theorem dispatch_eq (r : Registers) (mem : Memory) (pc w : Nat) :
    dispatch r mem pc w = execute r mem pc w := by
  have lanes_eq : laneStep r w = simd r w := by
    simp only [laneStep,simd,padEq]
  simp only [dispatch,execute,lanes_eq]

def tick (fetch : Reader) (s : Work) (x : Nat × Nat) : Work :=
  let pc := x.1
  let w := x.2
  let t := {s with ok := (s.pc == pc) && s.ok}
  let wrong := {s with ok := false}
  if w &&& 0x0a000000 == 0x08000000 then (move fetch t pc w).getD wrong
  else match dispatch s.regs (fun _ => none) pc w with
  | none => wrong
  | some e => ⟨e.next,applyWrites s.regs e.writes,s.stack,t.ok⟩

def eval (xs : List (Nat × Nat)) (fetch : Reader) (s : Frame) :=
  endBlock (xs.foldl (tick fetch) (beginBlock s))

end NiuePay.Trajectory
