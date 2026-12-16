import AdapterCall
import Timed

/-!
Read the middle of the Darwin timing closure. Each block sets up a call,
saves the observed and expected pairs at FP-64 and FP-48, compares the
full count, then tests the low byte of the status. Both B.NE instructions
have to reach the same assertion. The frame, return ABI (including SP,
FP and x19..x21 preservation) and nonreturning assertion remain premises.
-/
namespace NiuePay.A64.ClosureCalls
open NiuePay.Batch DescriptorMemory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Call where
  site : Nat
  totalsReg : Nat
  columnsReg : Nat
  lo : Word
  hi : Word
  expected : Word
  countFail : Nat
  statusFail : Nat

def Call.range (c : Call) := (c.lo, c.hi)

-- Sequential decoding keeps each BL and B.NE paired with its own PC.
private abbrev Read := StateT (Nat × List Nat) Option

private def take : Read Nat := fun
  | (pc, w :: ws) => some (w, pc + 1, ws)
  | _ => none

private def need (w : Nat) : Read Unit := do
  guard ((← take) = w)

/-- Unshifted MOVZ (W or X) and the three ORR Wd,WZR,#imm forms in
this body. These rotate a 16-bit run of ones right by 29..31 places.
MOVK Wd,#imm,LSL #16 replaces the high half and clears bits 32..63. -/
private def literal (reg : Nat) : Read Word := do
  let w ← take
  let rot := w / 65536 % 32
  let value ←
    if w % 32 = reg ∧ (w / 0x200000 = 0x294 ∨ w / 0x200000 = 0x694) then
      pure (w / 32 % 65536)
    else if 29 ≤ rot ∧ w = 0x32003fe0 + 65536 * rot + reg then
      pure (65535 <<< (32 - rot))
    else failure
  let some k := (← get).2.head? | failure
  if k % 32 = reg ∧ k / 0x200000 = 0x395 then
    let _ ← take
    return BitVec.ofNat 64 (value % 65536 + (k / 32 % 65536) * 65536)
  return BitVec.ofNat 64 value

private def mismatch : Read Nat := do
  let pc := (← get).1
  let w ← take
  guard (w / 0x1000000 = 0x54 ∧ w % 32 = 1)
  let disp := w / 32 % 0x80000
  if disp < 0x40000 then return pc + disp
  guard (0x80000 - disp ≤ pc)
  return pc - (0x80000 - disp)

private def block (early : Bool) : Read Call := do
  let saved ← if early then literal 21 else pure 0
  let add ← take
  let mov ← take
  let src0 := add / 32 % 32
  let src1 := mov / 65536 % 32
  guard (add = 0x91000000 + 32 * src0 ∧ mov = 0xaa0003e1 + 65536 * src1)
  let lo ← literal 2
  let hi ← literal 3
  let site := (← get).1
  let _ ← take  -- link checked at this site against the adapter entry below
  need 0xf81c03a0
  need 0x381c83a1
  let expected ← if early then pure saved else literal 8
  let counter := if early then 21 else 8
  need (0xf81d03a0 + counter)
  need 0x381d83bf
  need (0xeb00001f + 65536 * counter)
  let countFail ← mismatch
  need 0x72001c3f
  let statusFail ← mismatch
  return ⟨site, src0, src1, lo, hi, expected, countFail, statusFail⟩

private def blocks : Nat → Read (List Call)
  | 0 => pure []
  | k+1 => do
    let c ← block (k ≥ 14)
    let rest ← blocks k
    return c :: rest

def address (start : Word) (pc : Nat) := start + BitVec.ofNat 64 (4 * pc)

def jump (image : List Nat) (start slide : Word) (pc : Nat) :=
  image[pc]?.bind fun w => AdapterCall.bl w (slide + address start pc)

private def bound (image : List Nat) (start dest : Word) (pc : Nat) :=
  jump image start 0 pc = some (dest, address start (pc + 1))

private instance (im : List Nat) (s d : Word) (pc : Nat) : Decidable (bound im s d pc) := by
  unfold bound
  infer_instance

private def valid (image : List Nat) (start : Word) (c : Call) :=
  c.totalsReg = 31 ∧ c.columnsReg = 20 ∧ c.lo < c.hi ∧ c.expected = c.hi - c.lo ∧
    c.expected.toNat ≤ 65535 ∧ c.countFail = 278 ∧ c.statusFail = 278 ∧
    bound image start AdapterCall.start c.site

private instance (im : List Nat) (s : Word) (c : Call) : Decidable (valid im s c) := by
  unfold valid
  infer_instance

private def parse (image : List Nat) : Option (List Call) := do
  let (calls, pc, _) ← (blocks 16).run (14, image.drop 14)
  guard (pc = 261 ∧ image.length = 281)
  guard (image[278]? = some 0xd10103a0 ∧ image[279]? = some 0xd100c3a1)
  return calls

def decode (image : List Nat) (start panic : Word) : Option (List Call) :=
  match parse image with
  | none => none
  | some calls =>
    if bound image start panic 280 ∧ (calls.all fun c => decide (valid image start c)) = true
    then some calls else none

def agrees (image : List Nat) (start panic : Word) : Bool :=
  match decode image start panic with
  | none => false
  | some calls => decide (calls.length = 16 ∧ calls.map Call.range = measuredRanges)

variable {image : List Nat} {start panic : Word} {calls : List Call}

private theorem facts (h : agrees image start panic = true) :
    ∃ cs, decode image start panic = some cs ∧ cs.length = 16 ∧
      cs.map Call.range = measuredRanges ∧ bound image start panic 280 ∧
      ∀ c ∈ cs, valid image start c := by
  unfold agrees at h
  cases eq : decode image start panic with
  | none => simp [eq] at h
  | some cs =>
    simp [eq] at h
    refine ⟨cs, rfl, h.1, h.2, ?_⟩
    unfold decode at eq
    split at eq
    · contradiction
    · split at eq
      · rename_i ok
        cases Option.some.inj eq
        exact ⟨ok.1, fun c mem => of_decide_eq_true (List.all_eq_true.mp ok.2 c mem)⟩
      · contradiction

theorem ranges (h : agrees image start panic = true) :
    (decode image start panic).map (fun cs => cs.map Call.range) = some measuredRanges := by
  obtain ⟨cs, eq, _, plan, _⟩ := facts h
  rw [eq, Option.map_some, plan]

private theorem slideJump {pc : Nat} {dest : Word} (slide : Word)
    (h : bound image start dest pc) :
    jump image start slide pc = some (slide + dest, slide + address start (pc+1)) := by
  unfold bound jump at h
  rw [show (0 : Word) + address start pc = address start pc from BitVec.zero_add _,
    Option.bind_eq_some_iff] at h
  obtain ⟨word, getWord, bl⟩ := h
  exact Option.bind_eq_some_iff.mpr ⟨word, getWord, AdapterCall.relocate bl slide⟩

/-- The two B.NEs in every block reach the first word of the assertion.
Both the 16 adapter BLs and the assertion BL have their own PC and LR. -/
theorem linked (h : agrees image start panic = true) (slide : Word) :
    jump image start slide 280 = some (slide + panic, slide + address start 281) ∧
    ∃ cs, decode image start panic = some cs ∧ cs.length = 16 ∧
      ∀ c ∈ cs, c.countFail = 278 ∧ c.statusFail = 278 ∧
        jump image start slide c.site =
          some (slide + AdapterCall.start, slide + address start (c.site+1)) := by
  obtain ⟨cs, eq, len, _, fail, all⟩ := facts h
  refine ⟨slideJump slide fail, cs, eq, len, ?_⟩
  intro c mem
  obtain ⟨_, _, _, _, _, count, status, ok⟩ := all c mem
  exact ⟨count, status, slideJump slide ok⟩

/-- The ADD reads SP as register 31. The MOV reads the captured Columns
reference from x20. The two literals populate x2 and x3 in that order. -/
def Call.setup (c : Call) (x : Regs) : Fin 4 → Word
  | 0 => x c.totalsReg
  | 1 => x c.columnsReg
  | 2 => c.lo
  | 3 => c.hi

theorem arguments (h : agrees image start panic = true)
    (decoded : decode image start panic = some calls) (x : Regs) :
    ∀ c ∈ calls, c.setup x 0 = x 31 ∧ c.setup x 1 = x 20 ∧
      c.setup x 2 = c.lo ∧ c.setup x 3 = c.hi ∧ c.lo < c.hi ∧
      c.expected = c.hi - c.lo ∧ c.expected.toNat ≤ 65535 := by
  obtain ⟨cs, eq, _, _, _, all⟩ := facts h
  cases Option.some.inj (decoded.symm.trans eq)
  intro c mem
  obtain ⟨sp, columns, lt, size, fits, _⟩ := all c mem
  exact ⟨congrArg x sp, congrArg x columns, rfl, rfl, lt, size, fits⟩

abbrev ResultPair := Word × BitVec 8

def observe (x0 x1 : Word) : ResultPair := (x0, x1.setWidth 8)

/-- The TST w1,#0xff branch sees only the byte also saved by STURB.
High bits of x1 can change without any observable difference. -/
theorem lowByte (x0 x1 : Word) :
    (observe x0 x1).2 = 0 ↔ x1 &&& 0xff = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x1 &&& 0xff)]
  change (x1.setWidth 8).toNat = 0 ↔ _ = 0
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  exact (congrArg (fun n => n = 0) (Nat.and_two_pow_sub_one_eq_mod x1.toNat 8).symm).to_iff

/-- Execute the per-call assertions, stopping at the first failed test.
A successful exit reaches the tuple transfer at word 261. Missing or
surplus observations on that path give no completed execution. -/
private def tests : List Call → List ResultPair → Option Nat
  | [], [] => some 261
  | c :: cs, (count, status) :: rest =>
    if count = c.expected then
      if status = 0 then tests cs rest else some c.statusFail
    else some c.countFail
  | _, _ => none

def run (image : List Nat) (start panic : Word) (observed : List ResultPair) :=
  (decode image start panic).bind fun cs => tests cs observed

private theorem compareAll (ok : ∀ c ∈ calls, valid image start c) (observed : List ResultPair) :
    let expected := calls.map fun c => (c.hi - c.lo, (0 : BitVec 8))
    (tests calls observed = some 261 ↔ observed = expected) ∧
    (observed.length = calls.length → observed ≠ expected → tests calls observed = some 278) := by
  induction calls generalizing observed with
  | nil => cases observed <;> simp [tests]
  | cons c cs ih =>
    obtain ⟨_, _, _, size, _, countFail, statusFail, _⟩ := ok c (by simp)
    cases observed with
    | nil => simp [tests]
    | cons r rs =>
      obtain ⟨count, status⟩ := r
      have tail := ih (fun d mem => ok d (List.mem_cons_of_mem c mem)) rs
      by_cases matchCount : count = c.expected
      · by_cases matchStatus : status = 0
        · subst count status
          simpa [tests, size] using tail
        · simp [tests, matchCount, (show status ≠ 0#8 from matchStatus), statusFail]
      · simp [tests, matchCount, countFail, ← size]

theorem checked (h : agrees image start panic = true) (observed : List ResultPair) :
    run image start panic observed = some 261 ↔
      observed = measuredRanges.map (fun (lo, hi) => (hi - lo, 0)) := by
  obtain ⟨cs, eq, _, plan, _, all⟩ := facts h
  rw [run, eq, Option.bind_some, ← plan, List.map_map]
  exact (compareAll all observed).1

theorem rejected (h : agrees image start panic = true) (observed : List ResultPair)
    (size : observed.length = 16)
    (changed : observed ≠ measuredRanges.map (fun (lo, hi) => (hi - lo, 0))) :
    run image start panic observed = some 278 := by
  obtain ⟨cs, eq, len, plan, _, all⟩ := facts h
  rw [run, eq, Option.bind_some]
  rw [← plan, List.map_map] at changed
  exact (compareAll all observed).2 (size.trans len.symm) changed

/-- The first unequal pair determines the assertion. Neither list needs
to contain any observations after that pair. Running out of observations
after a wholly matching prefix is not a failed comparison. -/
def FirstFailure : List ResultPair → List ResultPair → Prop
  | a :: left, b :: right => b ≠ a ∨ FirstFailure left right
  | _, _ => False

private theorem failed (ok : ∀ c ∈ calls, valid image start c) (observed : List ResultPair) :
    tests calls observed = some 278 ↔
      FirstFailure (calls.map fun c => (c.hi - c.lo, 0)) observed := by
  induction calls generalizing observed with
  | nil => cases observed <;> simp [tests, FirstFailure]
  | cons c cs ih =>
    obtain ⟨_, _, _, size, _, countFail, statusFail, _⟩ := ok c (by simp)
    cases observed with
    | nil => simp [tests, FirstFailure]
    | cons pair rest =>
      obtain ⟨count, status⟩ := pair
      have tail := ih (fun d mem => ok d (List.mem_cons_of_mem c mem)) rest
      by_cases matched : count = c.expected
      · by_cases clean : status = 0
        · subst count status
          simpa [tests, FirstFailure, size] using tail
        · simp [tests, FirstFailure, matched, ← size, (show status ≠ 0#8 from clean), statusFail]
      · simp [tests, FirstFailure, matched, ← size, countFail]

theorem firstFailure (h : agrees image start panic = true) (observed : List ResultPair) :
    run image start panic observed = some 278 ↔
      FirstFailure (measuredRanges.map fun (lo,hi) => (hi-lo,0)) observed := by
  obtain ⟨cs, eq, _, plan, _, all⟩ := facts h
  rw [run, eq, Option.bind_some, ← plan, List.map_map]
  exact failed all observed

theorem stop (h : agrees image start panic = true)
    {good next : List ResultPair} {need actual : ResultPair}
    (plan : measuredRanges.map (fun (lo,hi) => (hi-lo,0)) = good ++ need :: next)
    (bad : actual ≠ need) (tail : List ResultPair) :
    run image start panic (good ++ actual :: tail) = some 278 := by
  rw [firstFailure h, plan]
  clear plan
  induction good with
  | nil => exact Or.inl bad
  | cons a prior ih => exact Or.inr ih


#print axioms ranges
#print axioms linked
#print axioms arguments
#print axioms lowByte
#print axioms checked
#print axioms rejected
#print axioms firstFailure
#print axioms stop
end NiuePay.A64.ClosureCalls
