import SailVectorLane
import TrajectoryDispatch

/-! Direct projection of the 19 reached __DecodeA64_DataProcFPSIMD
tags in the pinned Arm v9.4-A instrs64.sail. The operands here are
the ordered positional arguments of the source or C decoder. The
normal path assumes enabled SIMD/FP, no trapping or intervention, and
standard V, X and NZCV numbering. Only the reached widths, immediate
forms and lane indices are interpreted. FMOV is a bit transfer.
The execution bodies are hand projections of the Sail operations.
This is not an interpreter of arbitrary Sail or C functions. -/
namespace NiuePay.SailVector
open SailFields (Call)
open Trajectory.Dispatch (Origin sourceCall cCall same)
open RetailDecode (Registers Effect vec putX putV)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

inductive Logic where
  | both | either | exclusive | clear | select
  deriving DecidableEq

inductive Plan where
  | move (d n pos width : Nat)
  | clear (d bits : Nat)
  | repeatByte (d bits byte : Nat)
  | pairAdd (d n : Nat)
  | sum (d n : Nat)
  | largest (d n bits : Nat)
  | extend (d n width : Nat) (top : Bool)
  | widenAdd (d n m : Nat) (top : Bool)
  | arithmetic (d n m bits : Nat) (sub : Bool)
  | compare (d n m bits : Nat) (test higher : Bool)
  | bytes (d n m bits : Nat) (add : Bool)
  | logical (d n m bits : Nat) (op : Logic)
  deriving DecidableEq

def dataSize (q : Nat) := if q == 1 then 128 else 64

/-- Sail supplies MOVI fields h,g,f,e,d,cmode,c,b,a,op,Q in this
order. cmode 1110 with op 0 replicates the byte abcdefgh. The only
reached op 1 form expands an all-zero bit mask to 128 zero bits. -/
def immediate (h g f e d c b a : Nat) :=
  h + 2*g + 4*f + 8*e + 16*d + 32*c + 64*b + 128*a

def lower : Call → Option Plan
  | (11,[d,n,m,0,0,0]) => some (.bytes d n m 64 true)
  | (11,[d,n,m,3,0,1]) => some (.arithmetic d n m 128 false)
  | (13,[d,n,m,3,1,1]) => some (.arithmetic d n m 128 true)
  | (32,[d,n,3]) => some (.pairAdd d n)
  | (44,[d,n,m,0,q]) => some (.logical d n m (dataSize q) .both)
  | (45,[d,n,m,1,1]) => some (.logical d n m 128 .clear)
  | (47,[d,n,m,2,q]) => some (.logical d n m (dataSize q) .either)
  | (83,[d,0,0,0,0,0,14,0,0,0,1,1]) => some (.clear d 128)
  | (83,[rd,h,g,f,e,d,14,c,b,a,0,0]) =>
      some (.repeatByte rd 64 (immediate h g f e d c b a))
  | (88,[d,n,m,1,0]) => some (.logical d n m 64 .select)
  | (89,[d,n,m,0,q]) => some (.logical d n m (dataSize q) .exclusive)
  | (130,[d,n,1,3,0,1]) => some (.compare d n 0 128 false false)
  | (138,[d,n,m,0,1,0]) => some (.bytes d n m 64 false)
  | (140,[d,n,m,3,0,1]) => some (.compare d n m 128 true false)
  | (146,[d,n,0,m,3,1,1]) => some (.compare d n m 128 false true)
  | (295,[d,n,6,0,0,0]) => some (.move d n 0 32)
  | (295,[d,n,6,0,1,1]) => some (.move d n 0 64)
  | (763,[d,n,0,1,0]) => some (.sum d n)
  | (766,[d,n,0,m,2,1,q]) => some (.widenAdd d n m (q == 1))
  | (844,[d,n,0,0,1,q]) => some (.largest d n (dataSize q))
  -- USHLL with an effective shift of zero selects the low/high half.
  | (968,[d,n,0,1,1,0]) => some (.extend d n 8 false)
  | (968,[d,n,0,2,1,q]) => some (.extend d n 16 (q == 1))
  | (1022,[d,n,1,0]) => some (.move d n 0 8)
  | (1022,[d,n,24,1]) => some (.move d n 64 64)
  | _ => none

def decoded (o : Origin) (w : Nat) :=
  let call := match o with
    | .sail => sourceCall .simd w
    | .generated => cCall .simd w
  call.bind lower

theorem arguments (w : Nat) : decoded .generated w = decoded .sail w := by
  simp only [decoded,same]

def logic (op : Logic) (x y z : Nat) :=
  match op with
  | .both => x &&& y
  | .either => x ||| y
  | .exclusive => x ^^^ y
  | .clear => x &&& invert y
  | .select => selectBits x y z

/-- Every lane reads the incoming register file, including on aliases.
The final V write clears all bits above the computed value. -/
def writes (r : Registers) : Plan → List (Nat × Nat)
  | .move d n pos width => putX d (slice (vec r n) pos width)
  | .clear d bits => putV d (0 % 2^bits)
  | .repeatByte d bits byte => putV d (assemble 8 8 (fun _ => byte) % 2^bits)
  | .pairAdd d n => putV d (pairSum (vec r n))
  | .sum d n => putV d (sumBytes (vec r n) 8 % 2^16)
  | .largest d n bits => putV d (maxBytes (vec r n) (bits/8) % 2^8)
  | .extend d n width top =>
      putV d (assemble (64/width) (width*2) fun j =>
        slice (vec r n) ((if top then 64 else 0)+j*width) width)
  | .widenAdd d n m top =>
      putV d (assemble 2 64 fun j =>
        slice (vec r n) (64*j) 64 + slice (vec r m) ((if top then 64 else 0)+32*j) 32)
  | .arithmetic d n m bits sub =>
      let result := assemble 2 64 fun j =>
        let x := slice (vec r n) (64*j) 64
        let y := slice (vec r m) (64*j) 64
        if sub then x + 2^64 - y else x + y
      putV d (result % 2^bits)
  | .compare d n m bits test higher =>
      let result := assemble 2 64 fun j =>
        let x := slice (vec r n) (64*j) 64
        let y := slice (vec r m) (64*j) 64
        let yes := if test then x &&& y != 0 else
          if higher then decide (x > y) else x == 0
        if yes then 2^64-1 else 0
      putV d (result % 2^bits)
  | .bytes d n m bits add =>
      let result := assemble 8 8 fun j =>
        let x := slice (vec r n) (8*j) 8
        let y := slice (vec r m) (8*j) 8
        if add then x + y else if x == y then 255 else 0
      putV d (result % 2^bits)
  | .logical d n m bits op =>
      putV d (logic op (vec r n) (vec r m) (vec r d) % 2^bits)

/-- Exactly the SIMD arm of the dispatch order in RetailDecode.execute.
On the audited sites, the ordinary FPSIMD decoder always accepts it. -/
def chosen (w : Nat) :=
  !(w &&& 0x0a000000 == 0x08000000) && !(w &&& 0x1c000000 == 0x14000000) &&
    w &&& 0x0e000000 == 0x0e000000

def handler (o : Origin) (r : Registers) (pc w : Nat) : Option Effect :=
  (decoded o w).map fun p => ⟨(pc+4) % 2^64,writes r p,none⟩

#print axioms arguments
end NiuePay.SailVector
