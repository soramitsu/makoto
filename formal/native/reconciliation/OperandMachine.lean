import OperandCorpus
import DefinedReplies
import EntryCondition
import ExecutionCarry
import ExecutionReplies

/-! Supply the concrete helper interfaces for operand evaluation. The
input state is the common projection at the corresponding reads. -/
namespace NiuePay.OperandMachine
open OperandClosure OperandPlan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Registers where
  word : BitVec 32
  flags : EntryCondition.State
  fp : BitVec 64
  it : BitVec 8
  aarch32 : Bool
  t : Bool
  features : BitVec 4

def Registers.carry (r : Registers) : Bool := r.flags.nzcv.val.testBit 1

structure Bank where
  expand : ExecutionCarry.Bank
  functions : ExecutionReplies.Bank

def respond (b : Bank) (c : Bool) (r : Registers) : DefinedReplies.Interface :=
  fun key args =>
    let carry := ExecutionCarry.reply (ExecutionCarry.pair c b.expand) r.carry key args
    if carry < 0 then
      (ExecutionReplies.answer b.functions r.fp key args).map Int.ofNat
    else some carry

theorem replies (a b : Bank) (same : b = a) (r : Registers) :
    respond b true r = respond a false r := by
  subst b
  unfold respond
  rw [ExecutionCarry.values a.expand _ rfl]

def environment (b : Bank) (c : Bool) (r : Registers) : DefinedReplies.Input :=
  ⟨r.word.toNat,EntryCondition.holds r.flags,respond b c r⟩

theorem environment_eq (a b : Bank) (same : b = a) (r : Registers) :
    environment b true r = environment a false r := by
  unfold environment
  rw [replies a b same]

/-- Totalize the reply function only after verifying availability for
the guard, value, and width expressions used by the selected trace. -/
theorem assigned (a b : Bank) (same : b = a) (r : Registers) (t : ExecutionWrites.Trace)
    (ok : DefinedReplies.supported (environment a false r) t)
    (entered : (!t.gated || EntryCondition.holds r.flags) = true) :
    ∃ j v, j < t.events.length ∧ ∀ u w : Int,
      ExecutionWrites.observe (DefinedReplies.total (environment a false r) u) false t = some (j,v) ∧
      ExecutionWrites.observe (DefinedReplies.total (environment b true r) w) true t = some (j,v) := by
  obtain ⟨j,v,h,eq⟩ := ExecutionWrites.terminal (DefinedReplies.total (environment a false r) 0)
    t entered
  refine ⟨j,v,h,fun u w => ?_⟩
  rw [environment_eq a b same,DefinedReplies.independent _ u t ok,
      DefinedReplies.independent _ w t ok]
  exact ⟨eq false,eq false⟩

def vector (c : Bool) (r : Registers) (op : BitVec 1) (mode : BitVec 4)
    (x : BitVec 8) : ExecutionHelpers.Result :=
  let bank := if c then ExecutionHelpers.fromC else ExecutionHelpers.fromSail
  let table := bank.simd r.aarch32 (ExecutionHelpers.supports c r.features)
  ExecutionHelpers.expand c x.toNat table (op.toNat*16+mode.toNat)

theorem vector_eq (r : Registers) : vector true r = vector false r := by
  funext a b z
  simp only [vector,ExecutionHelpers.paired,ExecutionHelpers.supports_eq,
    ExecutionHelpers.expand_eq,Bool.false_eq_true,↓reduceIte]

def simd (c : Bool) (r : Registers) (op : BitVec 1) (mode : BitVec 4)
    (x : BitVec 8) : BitVec 64 :=
  match vector c r op mode x with
  | .supplied (.word 64 v) => BitVec.ofNat 64 v
  | _ => 0

theorem normal_vector (r : Registers) (op : BitVec 1) (mode : BitVec 4)
    (x : BitVec 8) (bits : BitVec 64)
    (ok : vector false r op mode x = .supplied (.word 64 bits.toNat)) (c : Bool) :
    simd c r op mode x = bits := by
  cases c <;> simp [simd,vector_eq,ok]

def context (b : Bank) (c : Bool) (r : Registers) : Context :=
  ⟨DefinedReplies.total (environment b c r) 0,fun _ _ => none,
    (if c then ExecutionHelpers.fromC else ExecutionHelpers.fromSail),
    ⟨r.word.toNat,r.carry,r.aarch32,r.fp,r.features⟩,rfl,
    r.aarch32 && r.t,r.it,simd c r⟩

theorem context_eq (a b : Bank) (same : b = a) (r : Registers) :
    context b true r = context a false r := by
  have eq : simd true r = simd false r := by unfold simd; rw [vector_eq]
  let build (fn : DefinedReplies.Interface) : Context :=
    ⟨DefinedReplies.total ⟨r.word.toNat, EntryCondition.holds r.flags, fn⟩ 0,fun _ _ => none,
     ExecutionHelpers.fromSail,⟨r.word.toNat,r.carry,r.aarch32,r.fp,r.features⟩,rfl,
     r.aarch32 && r.t,r.it,simd false r⟩
  simp only [context,eq,ExecutionHelpers.paired,Bool.false_eq_true,↓reduceIte]
  exact congrArg build (replies a b same r)

def backed (b : Bank) (r : Registers) (p : OperandCorpus.Program) :=
  (∀ s ∈ p.1, DefinedReplies.supported (environment b false r) s.t) ∧
  (∀ t, Formula.writes t ∈ p.2 → DefinedReplies.supported (environment b false r) t)

def admissible (x : Context) (p : OperandCorpus.Program) :=
  ∃ ok : usable x p.1, ∀ f ∈ p.2, ready (install x p.1 ok) f

def invoke (x : Context) (p : OperandCorpus.Program) (h : admissible x p)
    (c : Bool) : Option (List Scalar.Arg) :=
  call c (entries (install x p.1 h.choose) p.2 h.choose_spec)

theorem supplied (a b : Bank) (same : b = a) (r : Registers) (p : OperandCorpus.Program)
    (lhs : admissible (context a false r) p) :
    ∃ rhs : admissible (context b true r) p, ∃ vs,
      vs.length = p.2.length ∧ invoke (context a false r) p lhs false = some vs ∧
      invoke (context b true r) p rhs true = some vs := by
  rw [context_eq a b same]
  obtain ⟨vs,h,eq⟩ := complete_row _ _ lhs.choose _ lhs.choose_spec
  exact ⟨lhs,vs,h,eq false,eq true⟩

#print axioms replies
#print axioms environment_eq
#print axioms assigned
#print axioms vector_eq
#print axioms normal_vector
#print axioms context_eq
#print axioms supplied
end NiuePay.OperandMachine
