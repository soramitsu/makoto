import SailMemoryRead
import SailMemorySites

/-! Project the ordinary memory handlers from their decoded operands.
These are indivisible transfers on the flat byte map. The grouping
metadata uses the retail observer convention, not an event-order proof. -/
namespace NiuePay.SailMemory
open RetailDecode (Registers Memory Effect cut field xreg putX vec putV)
open Trajectory.Dispatch (Origin)
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32768

def issue (r : Registers) (m : Memory) (pc : Nat) (p : Plan) : Option Effect := do
  let delta ← p.offset.map (Offset.value r)
  let adjusted := cut (r p.n + delta) 64
  let a := if p.post then r p.n else adjusted
  let width := if p.pair then p.size*2 else p.size
  guard (a + width ≤ 2^64)
  let bits := p.size*8
  let read := if p.simd then vec r else xreg r
  let write := if p.simd then putV else putX
  let v ← if p.store then
      some (cut (read p.d) bits + if p.pair then cut (read p.second) bits <<< bits else 0)
    else gather m a width
  let wb := if p.writeback then [(p.n,adjusted)] else []
  let dst := if p.store then [] else write p.d (cut v bits) ++
    if p.pair then write p.second (v >>> bits) else []
  let unit := if p.pair && !p.simd && a % 16 == 0 then 16
    else if a % 16 + min 8 p.size > 16 then 1 else min 8 p.size
  return ⟨cut (pc+4) 64,wb ++ dst,some ⟨p.store,a,width,v,unit⟩⟩

def handler (o : Origin) (r : Registers) (m : Memory) (pc w : Nat) :=
  (decoded o w).bind (issue r m pc)

theorem secondUnused (p : Plan) (r : Registers) (m : Memory) (pc : Nat) :
    issue r m pc (normalize p) = issue r m pc p := by
  unfold normalize
  split
  · rfl
  · rename_i h
    simp only [issue,h,Bool.false_eq_true,if_false]

theorem displacement (w size : Nat) (two : Bool) (r : Registers) :
    (offset w size two).map (Offset.value r) =
    (let op := w >>> 22
     if two then some (RetailDecode.signed (field w 15 7) 7 * size)
     else if op == 0x3e4 || op == 0x3e5 then some (field w 10 12 * size)
     else if [0x38606800,0xf8607800,0xfc606800].contains (w &&& 0xffe0fc00) then
       some (xreg r (field w 16 5) * (if w.testBit 12 then size else 1))
     else if [0xe0,0x3e0,0x3e1].contains op && field w 10 2 == 0 then
       some (RetailDecode.signed (field w 12 9) 9)
     else none) := by
  simp only [offset]
  repeat' first | rfl | split

private theorem bindIf {α β : Type} (c : Prop) [Decidable c] (x y : Option α) (f : α → Option β) :
    ((if c then x else y) >>= f) = if c then (x >>= f) else (y >>= f) := by
  split <;> rfl

theorem transfer (r : Registers) (m : Memory) (pc w : Nat) :
    issue r m pc (plan w) = RetailDecode.transfer r m pc w := by
  simp only [issue,plan,displacement,readEq]
  simp only [bindIf]
  rfl

theorem agrees {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true)
    (o : Origin) (r : Registers) (m : Memory) :
    handler o r m pc w = RetailDecode.execute r m pc w := by
  rw [handler,fields site h,Option.bind_some,secondUnused,transfer]
  unfold chosen at h
  simp only [RetailDecode.execute,h,if_true,Option.pure_def,bind]
  cases RetailDecode.transfer r m pc w <;> rfl

/-- SP predecrement and postincrement, zero-register store and load,
a last-byte fault, and a request that would wrap the address space. -/
theorem examples :
    issue (fun _ => 160) (fun _ => none) 0 (pair 0 31 1 108 8 true true false true) =
      some ⟨4,[(31,0)],some ⟨true,0,16,160+(160 <<< 64),8⟩⟩ ∧
    issue (fun _ => 0) (fun i => some (if i = 8 then 1 else 0)) 0
        (pair 0 31 1 20 8 false true true true) =
      some ⟨4,[(31,160),(33,0),(34,1)],some ⟨false,0,16,2^64,8⟩⟩ ∧
    issue (fun _ => 1) (fun _ => none) 0 (single 31 0 1 true false (.imm 0)) =
      some ⟨4,[],some ⟨true,1,1,0,1⟩⟩ ∧
    issue (fun _ => 0) (fun _ => some 7) 0 (single 31 0 1 false false (.imm 0)) =
      some ⟨4,[],some ⟨false,0,1,7,1⟩⟩ ∧
    issue (fun _ => 0) (fun i => if i = 7 then none else some 0) 0
      (single 0 1 8 false false (.imm 0)) = none ∧
    issue (fun _ => 2^64-7) (fun _ => some 0) 0 (single 0 1 8 false false (.imm 0)) = none :=
  by decide +kernel

#print axioms examples
#print axioms secondUnused
#print axioms displacement
#print axioms transfer
#print axioms agrees
end NiuePay.SailMemory
