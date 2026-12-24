import SailVector

/-! A proof-only description of the reference SIMD branches. The
handler in SailVector reads positional arguments, never this table.
The table separates a finite operand-agreement check from the proof
about all inputs to the register file. -/
namespace NiuePay.SailVector
open RetailDecode (Registers Memory Effect vec putX putV cut field mask lanes)
open Trajectory.Dispatch (Origin sourceCall)
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def reference (w : Nat) : Option Plan :=
  let d := cut w 5
  let n := field w 5 5
  let m := field w 16 5
  let high := w.testBit 30
  let size := if high then 128 else 64
  let key := w &&& 0xffe0fc00
  let unary := w &&& 0xfffffc00
  if unary == 0x4e183c00 then some (.move d n 64 64)
  else if unary == 0x0e013c00 then some (.move d n 0 8)
  else if unary == 0x9e660000 then some (.move d n 0 64)
  else if unary == 0x1e260000 then some (.move d n 0 32)
  else if w &&& 0xffffffe0 == 0x6f00e400 then some (.clear d size)
  else if w &&& 0xfff8fc00 == 0x0f00e400 then
    some (.repeatByte d size (field w 16 3 * 32 + field w 5 5))
  else if unary == 0x5ef1b800 then some (.pairAdd d n)
  else if unary == 0x2e303800 then some (.sum d n)
  else if unary == 0x2e30a800 || unary == 0x6e30a800 then some (.largest d n size)
  else if [0x2f08a400,0x2f10a400,0x6f10a400].contains unary then some (.extend d n m high)
  else if key == 0x2ea01000 || key == 0x6ea01000 then some (.widenAdd d n m high)
  else if key == 0x4ee08400 || key == 0x6ee08400 then
    some (.arithmetic d n m size (w.testBit 29))
  else if key == 0x4ee08c00 || key == 0x6ee03400 || unary == 0x4ee09800 then
    some (.compare d n m size (key == 0x4ee08c00) (key == 0x6ee03400))
  else if key == 0x0e208400 || key == 0x2e208c00 then
    some (.bytes d n m size (key == 0x0e208400))
  else if key == 0x0e201c00 || key == 0x4e201c00 then some (.logical d n m size .both)
  else if key == 0x0ea01c00 || key == 0x4ea01c00 then some (.logical d n m size .either)
  else if key == 0x2e201c00 || key == 0x6e201c00 then some (.logical d n m size .exclusive)
  else if key == 0x4e601c00 then some (.logical d n m size .clear)
  else if key == 0x2e601c00 then some (.logical d n m size .select)
  else none

private theorem mapped {α β : Type} (f : α → β) (p : Prop) [Decidable p] (x y : Option α) :
    (if p then x else y).map f = if p then x.map f else y.map f := by split <;> rfl

private theorem from64 (d x pos : Nat) : putX d (slice x pos 64) = putX d (x >>> pos) := by
  rw [slice,Nat.shiftRight_eq_div_pow]
  simp only [putX,← low,Nat.mod_mod]

private theorem fromLow (x b : Nat) : slice x 0 b = cut x b := by
  rw [slice,Nat.pow_zero,Nat.div_one,low]

private theorem fill : 2^64-1 = mask 64 := by decide

theorem simd (r : Registers) (w : Nat) :
    RetailDecode.simd r w = (reference w).map (writes r) := by
  simp only [reference,mapped,Option.map_none,Option.map_some,writes,logic,packed,pair,
    addLong,maximum,complement,selection,from64,Nat.shiftRight_zero]
  simp only [fromLow]
  simp only [elem,low,fill,RetailDecode.simd,Option.pure_def,bind,Option.bind_some]

def accepts (w : Nat) :=
  if chosen w then (reference w).isSome && decide (decoded .sail w = reference w)
  else true

theorem inventory : sites.all (fun s => accepts s.2) = true := by decide +kernel

def reached := (sites.filter fun s => chosen s.2).map Prod.snd

theorem count :
    reached.length = 166 ∧ reached.eraseDups.length = 161 ∧
    ((reached.filterMap fun w => (sourceCall .simd w).map Prod.fst).eraseDups.length = 19) := by
  decide +kernel

theorem agrees {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true)
    (o : Origin) (r : Registers) (m : Memory) :
    handler o r pc w = RetailDecode.execute r m pc w := by
  have ok := List.all_eq_true.mp inventory _ site
  simp only [accepts,h,if_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq : decoded o w = reference w := by
    cases o
    · exact ok.2
    · exact (arguments w).trans ok.2
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ok.1
  simp only [chosen,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  simp only [handler,eq,hp,Option.map_some,RetailDecode.execute,a,b,c,Bool.false_eq_true,
    if_false,if_true,simd r w,Option.pure_def,bind,Option.bind_some,low]

private def run (r : Registers) (call : SailFields.Call) :=
  (lower call).map (writes r)

/-- Changed inputs include Rn=Rd, a borrow in just one lane, changing
Q to pick the other half, a mask read from Rd, discarded XZR writes,
and unsupported changes to the USHLL shift and MOVI control bits. -/
theorem controls :
    run (fun i => if i = 33 then 2^64 else 1) (13,[0,0,1,3,1,1]) =
      some [(33,2^65-1)] ∧
    run (fun i => if i = 33 then 0xff else 1) (11,[0,0,1,0,0,0]) = some [(33,0)] ∧
    run (fun _ => 0xff11223344556677) (763,[1,1,0,1,0]) = some [(34,731)] ∧
    run (fun _ => 2^64 + 3) (968,[1,1,0,2,1,1]) = some [(34,1)] ∧
    run (fun _ => 2^64 + 3) (968,[1,1,0,2,1,0]) = some [(34,3)] ∧
    run (fun i => if i = 33 then 0xf0 else if i = 34 then 0xaa else 0x55)
      (88,[0,1,2,1,0]) = some [(33,0xa5)] ∧
    run (fun _ => 2^64 + 3) (1022,[1,1,24,1]) = some [(1,1)] ∧
    run (fun _ => 2^64 + 3) (1022,[31,1,24,1]) = some [] ∧
    run (fun _ => 0) (83,[1,1,0,1,0,0,14,0,0,1,0,0]) = some [(34,0x8585858585858585)] ∧
    invert (2^128+1) = 0 ∧ selectBits 0 0xff (2^128) = 0 ∧
    lower (968,[1,1,1,2,1,0]) = none ∧
    lower (83,[1,1,0,1,0,0,14,0,0,1,1,0]) = none := by decide +kernel

#print axioms simd
#print axioms inventory
#print axioms count
#print axioms controls
#print axioms agrees
end NiuePay.SailVector
