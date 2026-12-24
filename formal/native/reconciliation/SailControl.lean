import SailBranchExcSys
import RetailDecode

/-! Normal visible effects of the seven branch clauses used by retail.

The clause numbers and positional operands come from the two ordered
decoders. The functions below manually specialize the Sail handler bodies
for successful A64 execution with identity BranchAddr, no GCS, no debug
or profiling intervention and ordinary fall-through. The return form
has PAC disabled. Hidden branch annotations are outside this projection.
The clauses here don't issue data transfers. -/
namespace NiuePay.SailControl
open SailFields
open RetailDecode (Registers Memory Effect)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

inductive Plan where
  | jump (target : Nat) (link : Bool)
  | ret
  | flags (target code : Nat)
  | compare (target reg width : Nat) (isZero : Bool)
  | test (target reg bit : Nat)
  deriving DecidableEq, Repr

/-- SignExtend(imm @ 0b00, 64) before adding the PC. -/
def target (pc imm n : Nat) :=
  let delta := (4*imm) % 2^(n+2)
  let offset := if delta < 2^(n+1) then delta else 2^64 - 2^(n+2) + delta
  (pc + offset) % 2^64

/-- C shifts the unsigned field, converts to the indicated length,
sign-extends the bit string and masks the final 64-bit addition. -/
def compiledTarget (pc imm n : Nat) :=
  let x := (imm <<< 2) &&& (2^(n+2)-1)
  let y := if x.testBit (n+1) then x + (2^64-2^(n+2)) else x
  (pc+y) &&& (2^64-1)

theorem offset : compiledTarget = target := by
  funext pc imm n
  simp only [compiledTarget,target,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq,Nat.mul_comm imm,show (2:Nat)^2 = 4 by decide]
  let x := 4*imm % 2^(n+2)
  have bound : x < 2^(n+2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases pos : x < 2^(n+1)
  · rw [Nat.testBit_lt_two_pow pos,if_pos pos]
    rfl
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt pos) bound,
        if_neg pos,if_pos rfl,Nat.add_comm x]

/-- Positional parameters in the Sail decode_* calls. Reject unmodeled
return and test forms, even if their literal guard would pass. -/
def lower (address : Nat → Nat → Nat → Nat) (pc : Nat) : Call → Option Plan
  | (67,[imm,op]) | (68,[imm,op]) => some (.jump (address pc imm 26) (op == 1))
  | (69,[cond,imm]) => some (.flags (address pc imm 19) cond)
  | (94,[0,30,0,0,2,0]) => some .ret
  | (117,[rt,imm,op,sf]) | (118,[rt,imm,op,sf]) =>
    some (.compare (address pc imm 19) rt (if sf == 1 then 64 else 32) (op == 0))
  | (1009,[rt,imm,bit,1,0]) => some (.test (address pc imm 14) rt bit)
  | _ => none

def fromSource (pc w : Nat) :=
  (dispatch slice SailBranchExcSys.source w 0 (fun _ => true)).bind (lower target pc)

def fromC (pc w : Nat) :=
  (dispatch extract SailBranchExcSys.compiled w 0 (fun _ => true)).bind (lower compiledTarget pc)

theorem operands (pc w : Nat) : fromC pc w = fromSource pc w := by
  unfold fromC fromSource
  rw [SailBranchExcSys.arguments,offset]

/-- ConditionHolds on the supported encodings. Invert the result of
the upper three bits when the low bit is set. -/
def holds (nzcv cond : Nat) : Option Bool := do
  let base ← match cond / 2 with
    | 0 => some (nzcv.testBit 2)
    | 1 => some (nzcv.testBit 1)
    | 4 => some (nzcv.testBit 1 && !(nzcv.testBit 2))
    | _ => none
  return if cond % 2 == 1 then !base else base

theorem condition (f d : Nat) :
    RetailDecode.condition f d = holds f d := by
  by_cases small : d < 10
  · have cases10 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
        d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases10 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    change some (!(f.testBit 1) || f.testBit 2) = some (!(f.testBit 1 && !(f.testBit 2)))
    cases f.testBit 1 <;> cases f.testBit 2 <;> rfl
  · unfold RetailDecode.condition holds
    dsimp only
    split <;> try omega
    split <;> first | omega | rfl

def readX (r : Registers) (i width : Nat) :=
  if i = 31 then 0 else r i % 2^width

def effect (r : Registers) (pc : Nat) (plan : Plan) : Option Effect := do
  let next := (pc+4) % 2^64
  match plan with
  | .ret => return ⟨r 30,[],none⟩
  | .jump dest link => return ⟨dest,if link then [(30,next)] else [],none⟩
  | .flags dest code =>
    let yes ← holds (r 32) code
    return ⟨if yes then dest else next,[],none⟩
  | .compare dest i width isZero =>
    let zero := readX r i width == 0
    return ⟨if zero == isZero then dest else next,[],none⟩
  | .test dest i bit =>
    return ⟨if (readX r i 32).testBit bit then dest else next,[],none⟩

open RetailDecode (cut field signed xreg)

/-- Extract the static parts of the executable interpreter. The register
reads and branching below are justified for all states by 'evaluates'. -/
def independent (pc w : Nat) : Option Plan :=
  let d := cut w 5
  let dest := fun bits => cut (pc + signed (field w 5 bits) bits * 4) 64
  if w == 0xd65f03c0 then some .ret
  else if w >>> 26 == 5 || w >>> 26 == 37 then
    some (.jump (cut (pc + signed (cut w 26) 26 * 4) 64) (w.testBit 31))
  else if w >>> 24 == 0x54 then some (.flags (dest 19) d)
  else if w >>> 24 == 0x37 then some (.test (dest 14) d (field w 19 5))
  else if [0x35,0xb4,0xb5].contains (w >>> 24) then
    some (.compare (dest 19) d (if w.testBit 31 then 64 else 32) (!(w.testBit 24)))
  else none

theorem trunc (x n : Nat) : cut x n = x % 2^n := by
  simp only [cut,RetailDecode.mask, Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

theorem read (r : Registers) (i n : Nat) : cut (xreg r i) n = readX r i n := by
  simp only [trunc,xreg,readX]
  split <;> simp

theorem bit (r : Registers) (i w : Nat) :
    (readX r i 32).testBit (field w 19 5) = (xreg r i).testBit (field w 19 5) := by
  have lt : field w 19 5 < 32 := by
    rw [field,trunc]
    exact Nat.mod_lt _ (by decide)
  rw [← read,trunc,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]

theorem evaluates (r : Registers) (pc w : Nat) :
    RetailDecode.branch r pc w = (independent pc w).bind (effect r pc) := by
  simp only [RetailDecode.branch,independent]
  split
  · rfl
  split
  · simp only [Option.bind_some,effect,trunc]
    rfl
  split
  · rw [condition,Option.bind_some,effect,trunc (pc+4)]
    rfl
  split
  · rw [Option.bind_some,effect,bit,trunc (pc+4)]
    rfl
  by_cases hk : [0x35,0xb4,0xb5].contains (w >>> 24) = true
  · simp only [hk,guard,if_true,Option.bind_some,effect,read,trunc (pc+4)]
    cases w.testBit 24 <;> cases readX r (cut w 5) (if w.testBit 31 then 64 else 32) == 0 <;> rfl
  · simp only [hk,guard]
    rfl

def isBranch (w : Nat) := w &&& 0x1c000000 == 0x14000000

theorem execute (r : Registers) (mem : Memory) (pc w : Nat) (h : isBranch w = true) :
    RetailDecode.execute r mem pc w = (independent pc w).bind (effect r pc) := by
  have off : (w &&& 0x0a000000 == 0x08000000) = false := by
    have b := congrArg (fun n => Nat.testBit n 27) (eq_of_beq h)
    simp only [Nat.testBit_and] at b
    apply Bool.eq_false_iff.mpr
    intro yes
    have a := congrArg (fun n => Nat.testBit n 27) (eq_of_beq yes)
    simp only [Nat.testBit_and] at a
    change (w.testBit 27 && true) = false at b
    change (w.testBit 27 && true) = true at a
    exact Bool.noConfusion (b.symm.trans a)
  rw [← evaluates]
  unfold isBranch at h
  simp only [RetailDecode.execute,off,h,Bool.false_eq_true,if_false,if_true]
  cases RetailDecode.branch r pc w <;> rfl

theorem controls :
    fromSource 0x100 0x17ffffff = some (.jump 0xfc false) ∧
    fromC 0x100 0x97ffffff = some (.jump 0xfc true) ∧
    fromC 0x100 0xd65f03c0 = some .ret ∧ fromC 0x100 0xd65f0000 = none ∧
    fromC 0x100 0x54000010 = none ∧
    effect (fun _ => 2^32) 0x100 (.compare 0x200 0 32 true) = some ⟨0x200,[],none⟩ ∧
    effect (fun _ => 2^32) 0x100 (.compare 0x200 0 64 true) = some ⟨0x104,[],none⟩ ∧
    holds 2 8 = some true ∧ holds 6 8 = some false := by decide +kernel

#print axioms offset
#print axioms operands
#print axioms condition
#print axioms trunc
#print axioms read
#print axioms bit
#print axioms evaluates
#print axioms execute
#print axioms controls
end NiuePay.SailControl
