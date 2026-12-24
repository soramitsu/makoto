import SailDirect

/-! Recover effective operations from execute_* calls, rather than the
decode_* arguments used by SailDirect. The first number names the
execution routine in decode_export.ROUTINES. The remaining numbers are
the evaluated arguments in the actual parameter order. The enumeration
codes come from decode_paths.ENUM. Only the reached forms are supported. -/
namespace NiuePay.Body
open SailFields (Call)
open Trajectory.Dispatch (Origin)
open RetailDecode (Registers Memory Effect cut)
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option autoImplicit false

inductive Action where
  | branch (p : SailControl.Plan)
  | add (p : SailAddition.Plan)
  | scalar (p : SailScalar.Plan)
  | mem (p : SailMemory.Plan)
  | simd (p : SailVector.Plan)
  deriving DecidableEq

def nextPC (pc off : Nat) := (pc+off) % 2^64

def branches (pc : Nat) : Call → Option SailControl.Plan
  | (1,[width,isZero,off,t]) => some (.compare (nextPC pc off) t width (isZero == 1))
  | (2,[cond,off]) => some (.flags (nextPC pc off) cond)
  | (3,[pos,1,32,off,t]) => some (.test (nextPC pc off) t pos)
  | (4,[128,off]) => some (.jump (nextPC pc off) false)
  | (4,[129,off]) => some (.jump (nextPC pc off) true)
  | (5,[130,0,30,0,0,1]) => some .ret
  | _ => none

def additions : Call → Option SailAddition.Plan
  | (7,[d,width,m,n,s,sub]) => some (.reg d n m (s == 1) (sub == 1) (width == 64) true)
  | (8,[d,width,imm,n,s,sub]) => some (.imm d n imm (s == 1) (sub == 1) (width == 64))
  | (9,[d,width,m,n,s,0,0,sub]) => some (.reg d n m (s == 1) (sub == 1) (width == 64) false)
  | _ => none

def scalars : Call → Option SailScalar.Plan
  | (10,[d,64,0,1,n,61,60,0xffffffffffffffff,0xfffffffffffffff8]) => some (.left d n)
  | (10,[d,64,0,1,n,16,63,0xffffffffffff,0xffffffffffffffff]) => some (.right d n)
  | (11,[cond,width,flags,imm,n,1]) => some (.ccmp flags n cond imm true (width == 64))
  | (12,[cond,width,flags,m,n,1]) => some (.ccmp flags n cond m false (width == 64))
  | (13,[cond,d,width,1,0,m,n]) => some (.csinc d n m cond (width == 64))
  | (14,[d,width,imm,op,pos]) =>
    if op == 136 || op == 137 then
      some (.move d (imm <<< pos) width ((2^width - 1) - (65535 <<< pos)) (op == 136))
    else none
  | (15,[d,32,imm,n,133,flags]) => some (.logical d n imm false (flags == 1))
  | (15,[d,32,imm,n,134,0]) => some (.logical d n imm true false)
  | (16,[d,width,0,m,n,134,0,0,0]) => some (.orr d n m (width == 64))
  | (16,[d,64,1,m,n,134,0,0,0]) => some (.orn d n m)
  | _ => none

/-- The reference address expression scales a sign-extended immediate
before truncation. Recover its untruncated representative here. -/
def pair (d n t bits off post wb op : Nat) (simd : Bool) : Option SailMemory.Plan := do
  guard (op == 139 || op == 140)
  let size := bits/8
  let scaled := if off < 2^63 then off else (size-1)*2^64+off
  return ⟨d,n,t,size,op == 140,true,simd,post == 1,wb == 1,some (.imm scaled)⟩

def access : Call → Option SailMemory.Plan
  | (17,[64,op,n,0,off,0,0,0,d,t,tag,0,0]) =>
    if tag == (n != 31).toNat then pair d n t 64 off 0 0 op false else none
  | (18,[bits,op,n,0,off,post,0,d,t,tag,wb]) =>
    if tag == (wb == 1 || n != 31).toNat then pair d n t bits off post wb op true else none
  | (19,[bits,op,n,0,off,0,reg,0,0,d,tag,0,0])
  | (20,[bits,op,n,0,off,0,reg,0,0,d,tag,0,0]) =>
    if (op == 139 || op == 140) && tag == (n != 31).toNat &&
        reg == (if bits == 64 then 64 else 32) then
      some (SailMemory.single d n (bits/8) (op == 140) false (.imm off))
    else none
  | (21,[bits,3,m,139,n,0,0,reg,0,shift,0,d,1,0,0]) =>
    if reg == (if bits == 64 then 64 else 32) then
      some (SailMemory.single d n (bits/8) false false (.reg m (2^shift)))
    else none
  | (22,[bits,3,m,139,n,0,0,shift,d,1,0]) =>
    some (SailMemory.single d n (bits/8) false true (.reg m (2^shift)))
  | _ => none

def vectors : Call → Option SailVector.Plan
  | (6,[d,bits,width,n,155,0]) => if width == bits then some (.move d n 0 bits) else none
  | (23,[d,64,2,32,m,n,part,0,1]) => some (.widenAdd d n m (part == 1))
  | (24,[d,64,8,8,m,n,0]) => some (.bytes d n m 64 true)
  | (24,[d,128,2,64,m,n,sub]) => some (.arithmetic d n m 128 (sub == 1))
  | (25,[0,d,64,8,8,m,n]) => some (.bytes d n m 64 false)
  | (25,[1,d,128,2,64,m,n]) => some (.compare d n m 128 true false)
  | (26,[0,d,128,2,64,m,n,1]) => some (.compare d n m 128 false true)
  | (27,[d,bits,0,m,n,133]) => some (.logical d n m bits .both)
  | (27,[d,bits,1,m,n,133]) => some (.logical d n m bits .clear)
  | (27,[d,bits,0,m,n,134]) => some (.logical d n m bits .either)
  | (28,[d,bits,m,n,143]) => some (.logical d n m bits .exclusive)
  | (28,[d,bits,m,n,144]) => some (.logical d n m bits .select)
  | (29,[147,d,128,2,64,n]) => some (.compare d n 0 128 false false)
  | (30,[128,0,151,d]) => some (.clear d 128)
  | (30,[64,x,151,d]) =>
    if x == x%256 * 0x0101010101010101 then some (.repeatByte d 64 (x%256)) else none
  | (31,[d,64,8,8,n,1]) => some (.sum d n)
  | (32,[d,128,64,n,142]) => some (.pairAdd d n)
  | (33,[d,bits,k,8,0,n,1]) => if k * 8 == bits then some (.largest d n bits) else none
  | (34,[d,64,k,size,n,part,0,1]) =>
    if k * size == 64 then some (.extend d n size (part == 1)) else none
  | (35,[d,32,8,64,0,n]) => some (.move d n 0 8)
  | (35,[d,64,64,128,1,n]) => some (.move d n 64 64)
  | _ => none

def action (pc : Nat) (req : Call) : Option Action :=
  if req.1 ≤ 5 then (branches pc req).map .branch
  else if req.1 == 6 || req.1 > 22 then (vectors req).map .simd
  else if req.1 ≤ 9 then (additions req).map .add
  else if req.1 ≤ 16 then (scalars req).map .scalar
  else (access req).map .mem

def issue (r : Registers) (m : Memory) (pc : Nat) : Action → Option Effect
  | .branch p => SailControl.effect r pc p
  | .mem p => SailMemory.issue r m pc p
  | .add p => some ⟨cut (pc+4) 64,SailAddition.writes r p,none⟩
  | .scalar p => (SailScalar.writes r p).map fun w => ⟨cut (pc+4) 64,w,none⟩
  | .simd p => some ⟨(pc+4)%2^64,SailVector.writes r p,none⟩

def expected (pc w : Nat) : Option Action :=
  if SailControl.isBranch w then (SailControl.fromSource pc w).map .branch
  else if SailAddition.chosen w then (SailAddition.decoded .sail w).map .add
  else if SailMemory.chosen w then (SailMemory.decoded .sail w).map .mem
  else if SailScalar.chosen w then (SailScalar.decoded .sail w).map .scalar
  else if SailVector.chosen w then (SailVector.decoded .sail w).map .simd
  else none

theorem prior (r : Registers) (m : Memory) (pc w : Nat) :
    (expected pc w).bind (issue r m pc) = SailDirect.dispatch .sail r m pc w := by
  unfold expected SailDirect.dispatch
  split
  · cases SailControl.fromSource pc w <;> rfl
  split
  · unfold SailAddition.handler
    cases SailAddition.decoded .sail w <;> rfl
  split
  · unfold SailMemory.handler
    cases SailMemory.decoded .sail w <;> rfl
  split
  · unfold SailScalar.handler
    cases SailScalar.decoded .sail w with
    | none => rfl
    | some v =>
      change (SailScalar.writes r v).map _ = (SailScalar.writes r v).bind _
      cases SailScalar.writes r v <;> rfl
  split
  · unfold SailVector.handler
    cases SailVector.decoded .sail w <;> rfl
  rfl

#print axioms prior
end NiuePay.Body
