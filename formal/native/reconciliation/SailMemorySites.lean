import TrajectoryDispatch

/-! Normal load/store calls in the little-endian retail run. This is a
manual specialization of the indexed, offset and pair clauses. It has
no tag checks, page-table translation, faults, or asynchronous effects. -/
namespace NiuePay.SailMemory
open SailFields (Call)
open RetailDecode (Registers Memory Effect cut field xreg putX vec putV)
open Trajectory.Dispatch (Origin sourceCall cCall same)
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

inductive Offset where
  | imm (value : Nat)
  | reg (m scale : Nat)
  deriving DecidableEq

def Offset.value (r : Registers) : Offset → Nat
  | .imm n => n
  | .reg m scale => xreg r m * scale

structure Plan where
  d : Nat
  n : Nat
  second : Nat
  size : Nat
  store : Bool
  pair : Bool
  simd : Bool
  post : Bool
  writeback : Bool
  offset : Option Offset
  deriving DecidableEq

def extend (x n : Nat) := if x < 2^(n-1) then x else 2^64 - 2^n + x

def pair (d n t k size : Nat) (store simd post wb : Bool) : Plan :=
  ⟨d,n,t,size,store,true,simd,post,wb,some (.imm (extend k 7 * size))⟩

def single (d n size : Nat) (store simd : Bool) (off : Offset) : Plan :=
  ⟨d,n,0,size,store,false,simd,false,false,some off⟩

/-- Only the reached widths and addressing modes are admitted. The
loads of pairs have distinct destinations. Register offsets are UXTX. -/
def lower : Call → Option Plan
  | (603,[d,n,t,k,1,1]) =>
    if d = t then none else some (pair d n t k 8 false true true true)
  | (605,[d,n,t,k,1,sz]) =>
    if d = t ∨ (sz ≠ 1 ∧ sz ≠ 2) then none
    else some (pair d n t k (4 * 2^sz) false true false false)
  | (607,[d,n,t,k,0,1]) => some (pair d n t k 8 true true false true)
  | (608,[d,n,t,k,0,sz]) =>
    if sz = 1 ∨ sz = 2 then some (pair d n t k (4 * 2^sz) true true false false)
    else none
  | (611,[d,n,t,k,1,2]) =>
    if d = t then none else some (pair d n t k 8 false false false false)
  | (617,[d,n,t,k,0,2]) => some (pair d n t k 8 true false false false)
  | (630,[d,n,k,1,3]) => some (single d n 8 false false (.imm (k*8)))
  | (648,[d,n,k,0,3]) => some (single d n 8 true false (.imm (k*8)))
  | (655,[d,n,1,3,m,1,3]) => some (single d n 8 false false (.reg m 8))
  | (656,[d,n,0,3,m,1,0]) => some (single d n 1 false false (.reg m 1))
  | (665,[d,n,0,3,m,1,3]) => some (single d n 8 false true (.reg m 1))
  | (680,[d,n,k,1,3]) => some (single d n 8 false false (.imm (extend k 9)))
  | (687,[d,n,k,0,3]) => some (single d n 8 true false (.imm (extend k 9)))
  | (688,[d,n,k,0,0]) => some (single d n 1 true false (.imm (extend k 9)))
  | _ => none

def chosen (w : Nat) := w &&& 0x0a000000 == 0x08000000

def decoded (o : Origin) (w : Nat) :=
  let args := match o with
    | .sail => sourceCall .memory w
    | .generated => cCall .memory w
  args.bind lower

/-- Comparison side only. Include the unused bits at 10 for single
transfers here so the expression coincides with the word interpreter. -/
def offset (w size : Nat) (two : Bool) : Option Offset :=
  let op := w >>> 22
  if two then some (.imm (RetailDecode.signed (field w 15 7) 7 * size))
  else if op == 0x3e4 || op == 0x3e5 then some (.imm (field w 10 12 * size))
  else if [0x38606800,0xf8607800,0xfc606800].contains (w &&& 0xffe0fc00) then
    some (.reg (field w 16 5) (if w.testBit 12 then size else 1))
  else if [0xe0,0x3e0,0x3e1].contains op && field w 10 2 == 0 then
    some (.imm (RetailDecode.signed (field w 12 9) 9))
  else none

def plan (w : Nat) : Plan :=
  let op := w >>> 22
  let two := [0x2a4,0x2a5,0x1b3,0x1b4,0x1b5,0x1b6,0x2b4,0x2b5].contains op
  let size := if op == 0xe0 || op == 0xe1 then 1 else
    if op == 0x2b4 || op == 0x2b5 then 16 else 8
  ⟨cut w 5,field w 5 5,field w 10 5,size,!(w.testBit 22),two,w.testBit 26,
    op == 0x1b3,op == 0x1b3 || op == 0x1b6,offset w size two⟩

def normalize (p : Plan) := if p.pair then p else {p with second := 0}

def accepts (w : Nat) :=
  if chosen w then decide (decoded .sail w = some (normalize (plan w))) else true

theorem inventory : sites.all (fun s => accepts s.2) = true := by decide +kernel

theorem count :
    (sites.filter fun s => chosen s.2).length = 323 ∧
    (sites.filter fun s => chosen s.2 && (plan s.2).pair).length = 148 ∧
    (sites.filter fun s => chosen s.2 && (plan s.2).store).length = 164 := by decide +kernel

theorem fields {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true) (o : Origin) :
    decoded o w = some (normalize (plan w)) := by
  have ok := List.all_eq_true.mp inventory _ site
  simp only [accepts,h,if_true,decide_eq_true_eq] at ok
  cases o
  · exact ok
  · simp only [decoded,same] at ok ⊢
    exact ok

#print axioms inventory
#print axioms count
#print axioms fields
end NiuePay.SailMemory
