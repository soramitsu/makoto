import AcquireTypes

/-!
The finish_grow specialization called by the bounded reservation code.
Reassemble the whole helper. Project the integer guards through the
fresh allocation edge, the external call and its two result paths.
The returned pointer p is supplied by malloc, including a null result.
Allocator internals and the callee's stack discipline remain external.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option format.width 200

def finishBase : Nat := 0x100039da8
def mallocBase : Nat := 0x10003e51c
def finishWords : List Nat := [
  0xd10143ff,0xa9015ff8,0xa90257f6,0xa9034ff4,0xa9047bfd,0x910103fd,
  0xaa0003f3,0xd2800014,0x9bc37caa,0x52800028,0x52800109,0xeb0a03ff,
  0x54000841,0x9b037caa,0xd2f0000b,0xcb04016b,0xeb0b015f,0x540007a8,
  0xaa0a03f4,0xb4000341,0xeb0a009f,0x540004e9,0xaa0103f8,0xaa0503f7,
  0xaa0203f6,0xf90007ff,0x52800108,0xf100209f,0xaa0403f5,0x9a888081,
  0x910023e0,0xaa1403e2,0x940011db,0x35000540,0xf94007e8,0xb4000508,
  0x9b187ee2,0xaa0803f5,0xaa0803e0,0xaa1603e1,0x940011bb,0xaa1603e0,
  0x940011a7,0xaa1503e0,0x1400001c,0xb40002b4,0xeb0a009f,0x540002a9,
  0xf90007ff,0x52800108,0xf100209f,0xaa0403f5,0x9a888081,0x910023e0,
  0xaa1403e2,0x940011c4,0x35000260,0xf94007e0,0xb50001c0,0x14000010,
  0xaa0403f5,0xaa0203e0,0xaa1403e1,0x940011e9,0xb5000100,0x1400000a,
  0xaa0403e0,0x14000005,0xaa0403f5,0xaa1403e0,0x94001197,0xb4000080,
  0xd2800008,0xf9000660,0x14000003,0xf9000675,0x52800028,0x52800209,
  0xf8296a74,0xf9000268,0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,
  0x910143ff,0xd65f03c0]

private def mov (d r : Nat) := 0xaa0003e0 + r*65536 + d
private def imm (d n : Nat) := 0x52800000 + n*32 + d
private def alu (op d n r : Nat) := op + r*65536 + n*32 + d
private def cmp (n r : Nat) := alu 0xeb000000 31 n r
private def addSP (d n : Nat) := 0x91000000 + n*1024 + 31*32 + d
private def pair (load : Bool) (d r k : Nat) := Bridge.Exit.pair load d r 31 k
private def mem (load : Bool) (d r k : Nat) :=
  (if load then 0xf9400000 else 0xf9000000) + k/8*1024 + r*32 + d
private def bl (i addr : Nat) := 0x94000000 + (addr - (finishBase + 4*i))/4
private def branch (i dest : Nat) := 0x14000000 + (dest-i)
private def cond (i dest flag : Nat) := 0x54000000 + (dest-i)*32 + flag
private def cb (op i dest r : Nat) := op + (dest-i)*32 + r

-- Both out-of-line alignment checks have the same call sequence.
private def alignedCall (i : Nat) :=
  [mem false 31 31 8,imm 8 8,0xf1000000 + 8*1024 + 4*32 + 31,mov 21 4,
   alu 0x9a808000 1 4 8,addSP 0 8,mov 2 20,bl i 0x10003e594,cb 0x35000000 (i+1) 75 0]

private def assembleFinish :=
  [0xd1000000 + 80*1024 + 31*32 + 31,pair false 24 23 16,pair false 22 21 32,
   pair false 20 19 48,pair false 29 30 64,addSP 29 64,mov 19 0,0xd2800000 + 20,
   alu 0x9bc07c00 10 5 3,imm 8 1,imm 9 8,cmp 31 10,cond 12 78 1,
   alu 0x9b007c00 10 5 3,0xd2e00000 + 0x8000*32 + 11,alu 0xcb000000 11 11 4,
   cmp 10 11,cond 17 78 8,mov 20 10,cb 0xb4000000 19 45 1,
   cmp 4 10,cond 21 60 9,mov 24 1,mov 23 5,mov 22 2] ++
  alignedCall 32 ++
  [mem true 8 31 8,cb 0xb4000000 35 75 8,alu 0x9b007c00 2 23 24,mov 21 8,
   mov 0 8,mov 1 22,bl 40 0x10003e534,mov 0 22,bl 42 0x10003e4ec,mov 0 21,branch 44 72,
   cb 0xb4000000 45 66 20,cmp 4 10,cond 47 68 9] ++
  alignedCall 55 ++
  [mem true 0 31 8,cb 0xb5000000 58 72 0,branch 59 75,mov 21 4,mov 0 2,mov 1 20,
   bl 63 0x10003e648,cb 0xb5000000 64 72 0,branch 65 75,mov 0 4,branch 67 72,
   mov 21 4,mov 0 20,bl 70 mallocBase,cb 0xb4000000 71 75 0,
   0xd2800000 + 8,mem false 0 19 8,branch 74 77,mem false 21 19 8,imm 8 1,imm 9 16,
   alu 0xf8206800 20 19 9,mem false 8 19 0,pair true 29 30 64,pair true 20 19 48,
   pair true 22 21 32,pair true 24 23 16,addSP 31 80,0xd65f03c0]

theorem assembled : finishWords = assembleFinish ∧ finishWords.length = 86 := by decide +kernel

def mallocCall (slide : Word) :=
  finishWords[70]?.bind fun w => AdapterCall.bl w (slide + 0x100039ec0)

theorem mallocLink (slide : Word) :
    mallocCall slide = some (slide + 0x10003e51c,slide + 0x100039ec4) := by
  have raw : AdapterCall.bl 0x94001197 0x100039ec0 = some (0x10003e51c,0x100039ec4) :=
    by decide +kernel
  exact AdapterCall.relocate raw slide

def growArgs (n c : Nat) : Regs := fun i =>
  match i with
  | 2 | 4 | 5 => BitVec.ofNat 64 (width c)
  | 3 => BitVec.ofNat 64 n
  | _ => 0

theorem arguments (n c : Nat) :
    let x := growArgs n c
    let a := BitVec.ofNat 64 (width c)
    x 1 = 0 ∧ x 2 = a ∧ x 3 = BitVec.ofNat 64 n ∧ x 4 = a ∧ x 5 = a :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def upper (a b : Word) := BitVec.ofNat 64 (a.toNat * b.toNat / 2^64)

/-- Next basic block and X20 at the first exit from the size and
alignment tests. Only the edge to word 68 requests fresh malloc. -/
def finishRoute (x : Regs) : Nat × Word :=
  let h := upper (x 5) (x 3)
  let bytes := x 5 * x 3
  let ceiling := (0x8000000000000000 : Word) - x 4
  if h ≠ 0 then (78,0)
  else if bytes > ceiling then (78,0)
  else if x 1 ≠ 0 then (20,bytes)
  else if bytes = 0 then (66,bytes)
  else if x 4 ≤ bytes then (68,bytes) else (48,bytes)

theorem sizeBounds {n : Nat} (pos : 0 < n) (bound : n ≤ 65535) (c : Nat) :
    0 < width c ∧ width c ≤ 8 ∧ width c ≤ n * width c ∧ n * width c ≤ 524280 := by
  rcases widths c with h|h <;> rw [h] <;> omega

theorem product {n : Nat} (pos : 0 < n) (bound : n ≤ 65535) (c : Nat) :
    let a := BitVec.ofNat 64 (width c)
    let count := BitVec.ofNat 64 n
    upper a count = 0 ∧ a * count = BitVec.ofNat 64 (n * width c) ∧
      (a * count).toNat = n * width c ∧ a ≤ a * count ∧
      a * count ≤ (0x8000000000000000 : Word) - a := by
  obtain ⟨lo,hi,small,big⟩ := sizeBounds pos bound c
  have a := Boundary.fits (show width c < 2^64 by omega)
  have k := Boundary.fits (show n < 2^64 by omega)
  unfold Boundary.reg at a k
  have limit : (0x8000000000000000 : Word).toNat = 2^63 := rfl
  have ok : BitVec.ofNat 64 (width c) ≤ (0x8000000000000000 : Word) :=
    BitVec.le_def.mpr (by rw [a,limit]; omega)
  have low : (BitVec.ofNat 64 (width c) * BitVec.ofNat 64 n).toNat = n * width c := by
    rw [BitVec.toNat_mul,a,k,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)]
  dsimp only
  refine ⟨?_,?_,low,BitVec.le_def.mpr ?_,BitVec.le_def.mpr ?_⟩
  · rw [upper,a,k,Nat.mul_comm,Nat.div_eq_of_lt (by omega)]
    rfl
  · rw [BitVec.mul_comm,BitVec.ofNat_mul]
  · rw [a,low]
    exact small
  · rw [low,BitVec.toNat_sub_of_le ok,limit,a]
    omega

theorem routed {n : Nat} (pos : 0 < n) (bound : n ≤ 65535) (c : Nat) :
    finishRoute (growArgs n c) = (68,BitVec.ofNat 64 (n * width c)) := by
  obtain ⟨_,_,_,h4,h5⟩ := arguments n c
  obtain ⟨high,low,size,aligned,ok⟩ := product pos bound c
  have nz : BitVec.ofNat 64 (width c) * BitVec.ofNat 64 n ≠ 0 := by
    intro zero
    rw [zero] at size
    have h := sizeBounds pos bound c
    change 0 = _ at size
    omega
  rw [finishRoute,h4,h5,(arguments n c).2.2.1,(arguments n c).1,high,
    if_neg (by simp),if_neg (by rw [GT.gt,BitVec.lt_def]; exact Nat.not_lt.mpr (BitVec.le_def.mp ok)),if_neg (by simp),if_neg nz,if_pos aligned,low]

/-- Project the three stored words. X20 holds the requested size and
X21 holds the alignment over the allocator call. The pointer is X0
at return. Reject all layouts and branches outside this path. -/
def finishResult (slide : Word) (x : Regs) (p : Word) : Option (Word × Word × Word) := do
  let (pc,x20) := finishRoute x
  if finishWords ≠ assembleFinish ∨ pc ≠ 68 then none else
    let x21 := x 4
    let (dest,lr) ← mallocCall slide
    if dest ≠ slide + 0x10003e51c ∨ lr ≠ slide + 0x100039ec4 then none
    else if p = 0 then some (1,x21,x20) else some (0,p,x20)

def grow (n c : Nat) (p : Word) : Option (Word × Word × Word) :=
  if c < 8 ∧ n ≤ 65535 then finishResult 0 (growArgs n c) p else none

theorem grown {n c : Nat} (pos : 0 < n) (bound : n ≤ 65535) (hc : c < 8) (p : Word) :
    grow n c p = some (if p = 0 then (1,BitVec.ofNat 64 (width c),BitVec.ofNat 64 (n * width c))
                       else (0,p,BitVec.ofNat 64 (n * width c))) := by
  rw [grow,if_pos ⟨hc,bound⟩,finishResult,routed pos bound c,mallocLink]
  simp only [assembled.1,ne_eq,not_true_eq_false,or_self,if_false,Option.bind_eq_bind,Option.bind_some]
  split <;> rfl

#print axioms assembled
#print axioms mallocLink
#print axioms arguments
#print axioms sizeBounds
#print axioms product
#print axioms routed
#print axioms grown
end NiuePay.A64.Deferred.Capture.Projection.Acquire
