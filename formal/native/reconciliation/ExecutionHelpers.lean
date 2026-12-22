import ExecutionOperands

/-! Value projection at the paired decoder call. The helper paths emitted
by execution_helpers_paths.py have a finite control key. Data bits of
the immediate remain symbolic. Negative symbols invert their input.
All enum names are checked against the C ordinal inventory. -/
namespace NiuePay.ExecutionHelpers
open ExecutionOperands
set_option autoImplicit false

abbrev Pattern := List Int

def sourceBit (v : Nat) (b : Int) : Bool :=
  if b = 0 then false else if b = 1 then true else
  let selected := decide (v / 2^(b.natAbs - 2) % 2 = 1)
  if b < 0 then !selected else selected

def targetBit (v : Nat) (b : Int) : Bool :=
  if b = 0 then false else if b = 1 then true else
  (v.testBit (b.natAbs - 2)) != decide (b < 0)

theorem bit_eq (v : Nat) (b : Int) : targetBit v b = sourceBit v b := by
  unfold targetBit sourceBit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  by_cases h : b < 0 <;> simp [h]

def assemble (c : Bool) (x : Nat) : Pattern → Nat
  | [] => 0
  | b::xs =>
    let higher := assemble c x xs
    if c then higher <<< 1 ||| (targetBit x b).toNat
    else 2 * higher + (sourceBit x b).toNat

theorem lowBit (x : Nat) (b : Bool) :
    x <<< 1 ||| b.toNat = 2*x + b.toNat := by
  have lo : b.toNat < 2^1 := by cases b <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_two_pow_mul_add x lo i]
  have hs : (x <<< 1) / 2 = x := by rw [Nat.shiftLeft_eq]; omega
  cases b <;> cases i <;> simp [Nat.testBit_succ,hs]

theorem assembled_eq (x : Nat) (bs : Pattern) :
    assemble true x bs = assemble false x bs := by
  induction bs with
  | nil => rfl
  | cons b xs ih =>
    simp only [assemble, Bool.false_eq_true, ↓reduceIte, ih, bit_eq, lowBit]

theorem fits_wire (x : Nat) (bs : Pattern) : assemble false x bs < 2^bs.length := by
  induction bs with
  | nil => simp [assemble]
  | cons b xs ih =>
    simp only [assemble, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.pow_succ]
    cases sourceBit x b <;> simp <;> omega

/-- Pack a two-bit selector from two indexed bits. VRINTA negates
the low input bit, MOV does not. -/
inductive Input where
  | assembled (p : Pieces) (h : p.width ≤ 32)
  | pair (hi lo : Part) (single : lo.width = 1) (invert : Bool)

def input (c : Bool) (word : Nat) : Input → Nat
  | .assembled p _ =>
    if c then (p.run word).getD 0 else (p.read word).toNat
  | .pair hi lo _ invert =>
    if c then (subword hi word <<< 1) ||| (if invert then subword lo word ^^^ 1 else subword lo word)
    else 2 * (part hi word).toNat +
      (if invert then 1 - (part lo word).toNat else (part lo word).toNat)

theorem input_eq (word : Nat) (p : Input) : input true word p = input false word p := by
  cases p with
  | assembled p h => simp [input,ExecutionOperands.assembled word p h]
  | pair hi lo single invert =>
    have h := (part lo word).isLt
    have width : 2 ^ lo.width = 2 := by rw [single]
    rw [width] at h
    have r : (part lo word).toNat = 0 ∨ (part lo word).toNat = 1 := by omega
    have z := lowBit (part hi word).toNat false
    have o := lowBit (part hi word).toNat true
    simp only [input,Bool.false_eq_true,↓reduceIte,subword_eq]
    rcases r with r|r <;> rw [r] <;> cases invert <;> first | exact z | exact o

inductive Tag where
  | regShift | regExtend | shift | rm | rounding

structure Tables where
  tags : Tag → List Nat
  arm : List Pattern
  thumb : List Pattern
  vector : List Pattern
  simd : Bool → Bool → List (Option Pattern)

def Tag.kind : Tag → String
  | .regShift => "SRType"
  | .regExtend => "ExtendType"
  | .shift => "ShiftType"
  | .rm | .rounding => "FPRounding"

structure State where
  opcode : Nat
  carry : Bool
  aarch32 : Bool
  fpcr : BitVec 64
  aa64 : BitVec 4

inductive Rule where
  | lookup (key : Tag) (selector : Input)
  | current
  | immediate (thumb : Bool) (data : Input)
  | vector (fixed : Bool) (field data : Input)
  | simd (op mode data : Input)
  | byte (unsigned : Bool) (data : Input)
  | carry
  | unknownInt
  | unknownShift

inductive Result where
  | supplied (arg : Argument Unit)
  | reserved
  | invalidWidth
  | assertion
  | missing

def value (c : Bool) (x : Nat) (xs : List Pattern) (index : Nat) : Result :=
  match xs[index]? with
  | none => .missing
  | some [] => .reserved
  | some bits => .supplied (.word bits.length (assemble c x bits))

theorem value_eq (x : Nat) (xs : List Pattern) (i : Nat) :
    value true x xs i = value false x xs i := by
  unfold value
  split <;> simp [assembled_eq]

def constructor (t : Tables) (tag : Tag) (i : Nat) : Result :=
  match (t.tags tag)[i]? with
  | some n => .supplied (.tag tag.kind n)
  | none => .missing

def floating (c : Bool) (fixed : Bool) (data size : Nat) (bank : List Pattern) : Result :=
  if fixed then
    if size = 0 then value c data bank 1
    else if size = 1 then value c data bank 2
    else if size = 3 then value c data bank 0 else .invalidWidth
  else
    if size = 0 then .invalidWidth else value c data bank (size-1)

theorem floating_eq (fixed : Bool) (data size : Nat) (bank : List Pattern) :
    floating true fixed data size bank = floating false fixed data size bank := by
  simp only [floating,value_eq]

/-- The four bits are AA64EL0 through AA64EL3 in increasing order. -/
def supports (c : Bool) (flags : BitVec 4) : Bool :=
  let a := flags.getLsbD 0
  let b := flags.getLsbD 1
  let d := flags.getLsbD 2
  let e := flags.getLsbD 3
  if c then (if (if (if a then true else b) then true else d) then true else e)
  else ((a || b) || d) || e

theorem supports_eq (flags : BitVec 4) : supports true flags = supports false flags := by
  simp [supports]

def expand (c : Bool) (x : Nat) (xs : List (Option Pattern)) (i : Nat) : Result :=
  match xs[i]? with
  | none => .missing
  | some none => .assertion
  | some (some []) => .reserved
  | some (some bits) => .supplied (.word bits.length (assemble c x bits))

theorem expand_eq (x : Nat) (xs : List (Option Pattern)) (i : Nat) :
    expand true x xs i = expand false x xs i := by
  unfold expand
  split <;> simp [assembled_eq]

structure Choices where
  integer : Int
  srType : Fin 5

def emittedChoice : Choices := ⟨0,⟨0,by decide⟩⟩

def run (c : Bool) (t : Tables) (s : State) (u : Choices) : Rule → Result
  | .lookup k f => constructor t k (input c s.opcode f)
  | .current =>
    constructor t .rounding (if c then pack 2 (s.fpcr.toNat >>> 22) else s.fpcr.toNat / 2^22 % 4)
  | .immediate thumb p =>
    let x := input c s.opcode p
    value c x (if thumb then t.thumb else t.arm) (if c then x >>> 7 else x / 128)
  | .vector fixed f x => floating c fixed (input c s.opcode x) (input c s.opcode f) t.vector
  | .simd op mode x =>
    let i := input c s.opcode op
    let j := input c s.opcode mode
    expand c (input c s.opcode x) (t.simd s.aarch32 (supports c s.aa64)) (i * 16 + j)
  | .byte unsigned x =>
    let n := input c s.opcode x
    if c then
      match machineField (!unsigned) 8 n with
      | some r => .supplied (.number r)
      | none => .missing
    else .supplied (.number (sailField (!unsigned) 8 n))
  | .carry => .supplied (.word 1 s.carry.toNat)
  | .unknownInt => .supplied (.number (if c then 0 else u.integer))
  | .unknownShift => .supplied (.tag "SRType" (if c then 0 else u.srType.val))

theorem mode_eq (x : Nat) : pack 2 (x >>> 22) = x / 2^22 % 4 := by
  rw [packed _ _ (by decide),Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]

theorem selected_eq (a b : Tables) (same : b = a) (s : State) (r : Rule) (u : Choices) :
    run true b s u r = run false a s emittedChoice r := by
  subst b
  cases r <;> simp only [run, Bool.false_eq_true, ↓reduceIte, input_eq, value_eq, floating_eq,
    mode_eq,supports_eq,expand_eq,Nat.shiftRight_eq_div_pow _ 7,field_eq _ 8 _ (by decide),emittedChoice] <;> rfl

def deterministic : Rule → Bool
  | .unknownInt | .unknownShift => false
  | _ => true

theorem independent (a : Tables) (s : State) (r : Rule) (u v : Choices)
    (h : deterministic r) : run false a s u r = run false a s v r := by
  cases r <;> first | rfl | contradiction

example (t : Tables) (s : State) : run false t s ⟨7,⟨1,by decide⟩⟩ .unknownInt ≠
    run true t s emittedChoice .unknownInt := by intro h; cases h

#print axioms bit_eq
#print axioms lowBit
#print axioms assembled_eq
#print axioms fits_wire
#print axioms input_eq
#print axioms value_eq
#print axioms floating_eq
#print axioms supports_eq
#print axioms expand_eq
#print axioms mode_eq
#print axioms selected_eq
#print axioms independent

def Input.width : Input → Nat
  | .assembled p _ => p.width
  | .pair hi _ _ _ => hi.width+1

theorem bounds (w : Nat) (p : Input) : input false w p < 2^p.width := by
  cases p with
  | assembled p _ => exact (p.read w).isLt
  | pair hi lo single invert =>
    have h := (part lo w).isLt
    have width : 2 ^ lo.width = 2 := by rw [single]
    rw [width] at h
    have q := (part hi w).isLt
    simp only [input,Input.width,Bool.false_eq_true,↓reduceIte,Nat.pow_succ]
    split <;> omega

def valid (t : Tables) : Rule → Bool
  | .lookup k f => (t.tags k).length == 2^f.width
  | .current => (t.tags .rounding).length == 4
  | .immediate thumb p => p.width == 12 && (if thumb then t.thumb else t.arm).length == 32
  | .vector _ f x => f.width == 2 && x.width == 8 && t.vector.length == 3
  | .simd op mode x => op.width == 1 && mode.width == 4 && x.width == 8 &&
      (t.simd true true).length == 32 && (t.simd false true).length == 32 &&
      (t.simd true false).length == 32 && (t.simd false false).length == 32
  | .byte _ x => x.width == 8
  | _ => true

private theorem available (x : Nat) (xs : List Pattern) (i : Nat) (h : i < xs.length) :
    value false x xs i ≠ .missing := by
  unfold value
  rw [List.getElem?_eq_getElem h]
  cases xs[i] <;> simp

private theorem accessible (x : Nat) (xs : List (Option Pattern)) (i : Nat) (h : i < xs.length) :
    expand false x xs i ≠ .missing := by
  unfold expand
  rw [List.getElem?_eq_getElem h]
  cases xs[i] with
  | none => simp
  | some bits => cases bits <;> simp

private theorem named (t : Tables) (tag : Tag) (i : Nat) (h : i < (t.tags tag).length) :
    constructor t tag i ≠ .missing := by
  rw [constructor,List.getElem?_eq_getElem h]
  simp

theorem complete (t : Tables) (s : State) (r : Rule) (u : Choices) (ok : valid t r) :
    run false t s u r ≠ .missing := by
  cases r with
  | lookup k f =>
    apply named
    rw [beq_iff_eq.mp ok]
    exact bounds _ _
  | current =>
    apply named
    rw [beq_iff_eq.mp ok]
    exact Nat.mod_lt _ (by decide)
  | immediate thumb p =>
    have b := bounds s.opcode p
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1] at b
    apply available
    rw [ok.2]
    change input false s.opcode p / 128 < 32
    omega
  | vector fixed f x =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    have b := bounds s.opcode f
    rw [ok.1.1] at b
    simp only [run,floating]
    repeat' first | split | exact Result.noConfusion | apply available
    all_goals first | (rw [ok.2]; omega) | simp
  | simd op mode x =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    have b := bounds s.opcode op
    have j := bounds s.opcode mode
    rcases ok with ⟨⟨⟨⟨⟨⟨o,m⟩,_⟩,tt⟩,ft⟩,tf⟩,ff⟩
    rw [o] at b
    rw [m] at j
    apply accessible
    cases s.aarch32 <;> cases supports false s.aa64 <;> simp only [tt,ft,tf,ff] <;> omega
  | byte | carry | unknownInt | unknownShift => simp [run]

#print axioms bounds
#print axioms complete
end NiuePay.ExecutionHelpers
