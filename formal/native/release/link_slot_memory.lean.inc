import GuardModel
import LinkRegister

namespace Norito.Release.LinkSlotMemory
open Norito.Native.Flow

inductive Write where
  | none
  | immediate (base : Nat) (offset : Int) (size : Nat)
  | indexed (base index width : Nat)
  deriving DecidableEq, Repr

/-- Effective address before writeback. Unknown memory instructions fail closed. -/
def decodeWrite (w : Nat) : Option Write := do
  if ![4,6,12,14].contains (bits w 25 4) then return .none
  let rn := bits w 5 5
  let simd := bits w 26 1 == 1
  if w &&& 0x3a000000 == 0x28000000 then
    let mode := bits w 23 2
    let scale := bits w 30 2
    guard (mode != 0 && (if simd then scale ≤ 2 else scale == 0 || scale == 2))
    if bits w 22 1 == 1 then return .none
    let width : Nat := 4 * 2^(if simd then scale else scale/2)
    let off := if mode == 1 then 0 else signed (bits w 15 7) 7 * width
    return .immediate rn off (2*width)
  let cls := w &&& 0x3b000000
  if cls == 0x18000000 || w &&& 0xffe0fc00 == 0x4d40cc00 then return .none
  guard (cls == 0x39000000 || cls == 0x38000000)
  let opc := bits w 22 2
  if (if simd then opc % 2 == 1 else opc != 0) then return .none
  let width := if simd && opc == 2 then 16 else 2^(bits w 30 2)
  if cls == 0x39000000 then return .immediate rn (width * bits w 10 12 : Nat) width
  let mode := bits w 10 2
  if bits w 21 1 == 1 then
    guard (mode == 2 && [2,3,6,7].contains (bits w 13 3))
    return .indexed rn (bits w 16 5) width
  guard (mode != 2)
  return .immediate rn (if mode == 1 then 0 else signed (bits w 12 9) 9) width

/-- True records that X29 denotes entry SP minus 16. A callee preserves X29 under the Darwin ABI. -/
def nextFP (w depth : Nat) (known : Bool) : Bool :=
  if w &&& 0xffc003ff == 0x910003fd then depth == bits w 10 12 + 16
  else known && Guards.preservesFP w

/-- A decoded ADD X29,SP,#imm sets X29 from its incoming SP. Other accepted instructions
    preserve its incoming value, including the callee-saved ABI rule at returning calls. -/
def frameEffect (w depth : Nat) (top old new : Int) :=
  if w &&& 0xffc003ff == 0x910003fd then new = top - depth + bits w 10 12
  else Guards.preservesFP w = true → new = old

theorem frameOrigin {w depth : Nat} {known : Bool} {top old new : Int}
    (effect : frameEffect w depth top old new)
    (oldOrigin : known = true → old = top-16) (checked : nextFP w depth known = true) :
    new = top-16 := by
  unfold frameEffect at effect
  unfold nextFP at checked
  split at effect
  · rename_i setup
    simp [setup] at checked
    rw [effect,checked]
    omega
  · rename_i keep
    simp [keep] at checked
    exact (effect checked.2).trans (oldOrigin checked.1)

inductive Kind where
  | idle | stackStore | save | indirect
  deriving DecidableEq, Repr

def frameOffset (base depth : Nat) (off : Int) :=
  (if base == 31 then -(depth : Int) else -16) + off

def limit (owns : Bool) : Int := if owns then -8 else 0

def clear (owns : Bool) (start : Int) (width : Nat) := decide (start + width ≤ limit owns)

/-- A direct store stays below entry SP. In routines that save LR its whole byte window ends
    below the saved word, except for the actual FP/LR save decoded by LinkRegister. -/
def classify (ownsSlot fp : Bool) (w depth : Nat) : Option Kind :=
  match decodeWrite w with
  | none => none
  | some .none => some .idle
  | some (.indexed base _ _) => if base != 31 && base != 29 then some .indirect else none
  | some (.immediate base off width) =>
    if base != 31 && base != 29 then some .indirect
    else if base == 29 && !fp then none
    else
      let start := frameOffset base depth off
      match LinkRegister.decode w depth with
      | none => none
      | some .save =>
        if ownsSlot && base == 31 && start == -16 && width == 16 then some .save else none
      | some _ => if clear ownsSlot start width then some .stackStore else none

structure Row where
  pc : Nat
  word : Nat
  depth : Nat
  fp : Bool
  expected : Kind

/-- Check stack-depth and FP facts on every local edge including loop backedges. -/
def rowOK (env : Env) (lo hi : Nat) (ownsSlot : Bool) (depthAt : Nat → Nat)
    (fpAt : Nat → Bool) (r : Row) : Bool := Id.run do
  if r.depth != depthAt r.pc || r.fp != fpAt r.pc || classify ownsSlot r.fp r.word r.depth != some r.expected then
    return false
  let some edges := eval env lo hi r.word ⟨r.pc,r.depth⟩ | return false
  return edges.all fun e => match e with
    | .localStep q => lo ≤ q.pc && q.pc < hi && depthAt q.pc == q.depth &&
        (!fpAt q.pc || nextFP r.word r.depth r.fp)
    | .ret d | .tailCall _ d => d == 0
    | .stop => true

/-- One store or a call with a certified writable loan may change arbitrary bytes inside its range. -/
def writesWithin (a b : Int → α) (start stop : Int) := ∀ i, i < start ∨ stop ≤ i → b i = a i

def savedBytes (a b : Int → α) (top : Int) := ∀ i, top-8 ≤ i → i < top → b i = a i

theorem belowSlot {a b : Int → α} {start stop top : Int}
    (changed : writesWithin a b start stop) (below : stop ≤ top-8) : savedBytes a b top := by
  intro i h _; exact changed i (.inr (by omega))

theorem privateStop {owns fp : Bool} {w depth base width : Nat} {off : Int}
    (decoded : decodeWrite w = some (.immediate base off width))
    (accepted : classify owns fp w depth = some .stackStore) :
    frameOffset base depth off + width ≤ limit owns := by
  by_cases h : frameOffset base depth off + width ≤ limit owns
  · exact h
  have out : clear owns (frameOffset base depth off) width = false := by simp [clear,h]
  cases lr : LinkRegister.decode w depth with
  | none => simp [classify,decoded,lr] at accepted <;> grind
  | some operation => cases operation <;> simp [classify,decoded,lr,out] at accepted <;> grind

theorem checkedStorePreserves {a b : Int → α} {w depth base width : Nat} {off top : Int} {fp : Bool}
    (decoded : decodeWrite w = some (.immediate base off width))
    (accepted : classify true fp w depth = some .stackStore)
    (effect : writesWithin a b (top + frameOffset base depth off)
      (top + frameOffset base depth off + width)) : savedBytes a b top := by
  apply belowSlot effect
  have bound := privateStop decoded accepted
  change frameOffset base depth off + width ≤ -8 at bound
  omega

theorem inLoan {a b : Int → α} {start stop lo hi top : Int}
    (changed : writesWithin a b start stop) (fits : lo ≤ start ∧ stop ≤ hi)
    (separate : hi ≤ top-8 ∨ top ≤ lo) : savedBytes a b top := by
  intro i h₁ h₂; apply changed; omega

/-- A child may write its private stack and its exclusive loan. No condition on its LR or
    return address occurs in this memory theorem. -/
theorem callPreserves {a b : Int → α} {child lo hi top : Int}
    (effect : ∀ i, child ≤ i → (i < lo ∨ hi ≤ i) → b i = a i)
    (childBelow : child ≤ top-8) (separate : hi ≤ top-8 ∨ top ≤ lo) : savedBytes a b top := by
  intro i h₁ h₂; apply effect <;> omega

theorem trans {a b c : Int → α} {top : Int} (h : savedBytes a b top) (k : savedBytes b c top) :
    savedBytes a c top := by intro i lo hi; rw [k i lo hi,h i lo hi]

end Norito.Release.LinkSlotMemory
