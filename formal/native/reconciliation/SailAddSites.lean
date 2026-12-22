import SailAddition
import TrajectoryDispatch

/-! Projected normal integer addition and subtraction for the immediate,
unshifted register and carry forms. The positional calls use the ordered
Sail or generated C decoder. PSTATE.C supplies ADC/SBC carry. Only the
immediate form may use SP, and its flag-setting destination 31 discards
the result. No data memory effects are produced. -/
namespace NiuePay.SailAddition
open SailFields (Call)
open RetailDecode (Registers Memory Effect cut field xreg putX arithmetic)
open Trajectory.Dispatch (Origin sourceCall cCall same)
open HiddenRegisters (sites)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

inductive Plan where
  | imm (d n v : Nat) (flags sub wide : Bool)
  | reg (d n m : Nat) (flags sub wide carry : Bool)
  deriving DecidableEq

def lower : Call → Option Plan
  | (18,[d,n,x,sh,s,op,sf]) | (19,[d,n,x,sh,s,op,sf])
  | (20,[d,n,x,sh,s,op,sf]) | (21,[d,n,x,sh,s,op,sf]) =>
    some (.imm d n (if sh == 1 then x*4096 else x) (s == 1) (op == 1) (sf == 1))
  | (14,[d,n,0,m,0,s,op,sf]) | (15,[d,n,0,m,0,s,op,sf])
  | (16,[d,n,0,m,0,s,op,sf]) | (17,[d,n,0,m,0,s,op,sf]) =>
    some (.reg d n m (s == 1) (op == 1) (sf == 1) false)
  | (6,[d,n,m,s,op,sf]) | (7,[d,n,m,s,op,sf])
  | (8,[d,n,m,s,op,sf]) | (9,[d,n,m,s,op,sf]) =>
    some (.reg d n m (s == 1) (op == 1) (sf == 1) true)
  | _ => none

def immediate (w : Nat) := [0x91,0xd1,0xb1,0xf1,0x71].contains (w >>> 24)
def register (w : Nat) :=
  [0x8b000000,0xab000000,0xcb000000,0xeb000000,0x9a000000,0xba000000,0xfa000000].contains
    (w &&& 0xffe0fc00)
def chosen (w : Nat) := immediate w || register w

def decoded (origin : Origin) (w : Nat) :=
  let g := if immediate w then Trajectory.Dispatch.Group.immediate else .reg
  let args := match origin with
    | .sail => sourceCall g w
    | .generated => cCall g w
  args.bind lower

def plan (w : Nat) : Plan :=
  if immediate w then
    .imm (cut w 5) (field w 5 5) (field w 10 12 <<< (if w.testBit 22 then 12 else 0))
      (w.testBit 29) (w.testBit 30) (w.testBit 31)
  else .reg (cut w 5) (field w 5 5) (field w 16 5)
    (w.testBit 29) (w.testBit 30) (w.testBit 31) (!(w.testBit 24))

def accepts (w : Nat) :=
  if chosen w then
    decide (decoded .sail w = some (plan w)) &&
    !(w &&& 0x0a000000 == 0x08000000) && !(w &&& 0x1c000000 == 0x14000000) &&
    !(w &&& 0x0e000000 == 0x0e000000)
  else true

theorem inventory : sites.all (fun s => accepts s.2) = true := by decide +kernel

theorem count :
    (sites.filter fun s => immediate s.2).length = 67 ∧
    (sites.filter fun s => register s.2).length = 114 ∧
    (sites.filter fun s => chosen s.2).length = 181 := by decide +kernel

def alu (wide : Bool) (x y carry : Nat) (sub : Bool) :=
  let width := if wide then 64 else 32
  addWithCarry width (x % 2^width)
    (if sub then 2^width-1-y%2^width else y%2^width) carry

theorem implemented (wide : Bool) (x y c : Nat) (sub : Bool) (h : c ≤ 1) :
    alu wide x y c sub = arithmetic (if wide then 64 else 32) x y c sub := by
  cases wide
  · exact (arithmeticEq 31 x y c sub h).symm
  · exact (arithmeticEq 63 x y c sub h).symm

def writes (r : Registers) : Plan → List (Nat × Nat)
  | .imm d n v flags sub wide =>
    let z := alu wide (r n) v sub.toNat sub
    if flags then (32,z.2)::putX d z.1 else [(d,z.1)]
  | .reg d n m flags sub wide carry =>
    let input := if carry then field (r 32) 1 1 else sub.toNat
    let z := alu wide (xreg r n) (xreg r m) input sub
    if flags then (32,z.2)::putX d z.1 else putX d z.1

theorem scalar (r : Registers) (w : Nat) (h : chosen w = true) :
    RetailDecode.scalar r w = some (writes r (plan w)) := by
  have low : (w.testBit 30).toNat ≤ 1 := by cases w.testBit 30 <;> decide
  have flag : field (r 32) 1 1 ≤ 1 := by
    rw [field,SailControl.trunc]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2^1))
  by_cases imm : immediate w = true
  · rw [plan,if_pos imm,writes,implemented _ _ _ _ _ low]
    unfold immediate at imm
    simp only [RetailDecode.scalar,imm,if_true,Option.pure_def]
  · have key := (Bool.or_eq_true _ _).mp h |>.resolve_left imm
    rw [plan,if_neg imm,writes]
    unfold immediate at imm
    unfold register at key
    cases c : w.testBit 24
    · simp only [RetailDecode.scalar,imm,if_false,key,if_true,c,Bool.false_eq_true,
        Bool.not_false,implemented _ _ _ _ _ flag,Option.pure_def]
      rfl
    · simp only [RetailDecode.scalar,imm,if_false,key,if_true,c,Bool.not_true,
        Bool.false_eq_true,implemented _ _ _ _ _ low,Option.pure_def]
      rfl

def handler (o : Origin) (r : Registers) (pc w : Nat) : Option Effect :=
  (decoded o w).map fun p => ⟨cut (pc+4) 64,writes r p,none⟩

theorem agrees {pc w : Nat} (site : (pc,w) ∈ sites) (h : chosen w = true)
    (o : Origin) (r : Registers) (m : Memory) :
    handler o r pc w = RetailDecode.execute r m pc w := by
  have good := List.all_eq_true.mp inventory _ site
  simp only [accepts,h,if_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at good
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := good
  have eq : decoded o w = some (plan w) := by
    cases o
    · exact a
    · simp only [decoded,same] at a ⊢
      exact a
  simp only [handler,eq,Option.map_some,RetailDecode.execute,b,c,d,Bool.false_eq_true,
    if_false,scalar r w h,Option.pure_def,bind,Option.bind_some]

/-- Signed overflow, unsigned carry, subtraction with a borrow, WSP and
a flag-setting destination of 31. Nonzero register shifts are outside
the model, even if a shifted value happens to equal its source. -/
theorem controls :
    addWithCarry 32 0x7fffffff 1 0 = (0x80000000,9) ∧
    addWithCarry 64 0xffffffffffffffff 0 1 = (0,6) ∧
    alu false 0 0 0 true = (0xffffffff,8) ∧
    writes (fun _ => 0xffffffff) (.imm 31 31 1 false false false) = [(31,0)] ∧
    writes (fun _ => 7) (.imm 31 31 7 true true true) = [(32,6)] ∧
    lower (14,[1,2,1,3,0,0,0,1]) = none := by decide +kernel

#print axioms controls
#print axioms inventory
#print axioms count
#print axioms implemented
#print axioms scalar
#print axioms agrees
end NiuePay.SailAddition
