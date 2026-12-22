import TrajectoryRefl
import TrajectoryProgram
namespace NiuePay.Trajectory
open RetailDecode
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
abbrev Arithmetic := Nat → Nat → Nat → Nat → Bool → Nat × Nat
def aluOp (alu : Arithmetic) (r : Registers) (w : Nat) : Option (List (Nat × Nat)) := do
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
    let z := alu bits (r n) y sub.toNat sub
    return if flags then (32,z.2) :: putX d z.1 else [(d,z.1)]
  if [0x8b000000,0xab000000,0xcb000000,0xeb000000,
      0x9a000000,0xba000000,0xfa000000].contains key then
    let z := alu bits a b (if w.testBit 24 then sub.toNat else carry) sub
    return if flags then (32,z.2) :: putX d z.1 else putX d z.1
  if [0x9a803400,0x1a803400].contains key then
    let yes ← condition f (field w 12 4)
    return putX d (cut (if yes then a else b+1) bits)
  if [0xfa400000,0xfa402000,0xfa400800,0x7a400800,0x7a401800].contains key then
    let yes ← condition f (field w 12 4)
    let z := alu bits a (if w.testBit 11 then m else b) 1 true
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

def runOp (alu : Arithmetic) (r : Registers) (mem : Memory) (pc w : Nat) : Option Effect := do
  if w &&& 0x0a000000 == 0x08000000 then return ← transfer r mem pc w
  if w &&& 0x1c000000 == 0x14000000 then return ← branch r pc w
  let writes ← if w &&& 0x0e000000 == 0x0e000000 then laneStep r w else aluOp alu r w
  return ⟨cut (pc+4) 64,writes,none⟩


def op (alu : Arithmetic) (fetch : Reader) (s : Work) (x : Nat × Nat) : Work :=
  let pc := x.1
  let w := x.2
  let t := {s with ok := (s.pc == pc) && s.ok}
  let wrong := {s with ok := false}
  if w &&& 0x0a000000 == 0x08000000 then (move fetch t pc w).getD wrong
  else match runOp alu s.regs (fun _ => none) pc w with
  | none => wrong
  | some e => ⟨e.next,applyWrites s.regs e.writes,s.stack,t.ok⟩

def expand (alu : Arithmetic) (xs : List (Nat × Nat)) (fetch : Reader) (s : Frame) :=
  endBlock (xs.foldl (op alu fetch) (beginBlock s))


theorem standard : expand arithmetic = eval := by kernel_refl
#print axioms standard
end NiuePay.Trajectory
