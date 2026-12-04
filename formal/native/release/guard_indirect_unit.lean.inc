namespace Norito.Release.UnitGuards
open Norito.Release.GuardWrites

def signed (val width : Nat) : Int :=
  if val < 2^(width-1) then val else (val : Int) - 2^width

/-- Decode the unscaled, unsigned-immediate and paired stores in the guarded window. -/
def decodeStore (w : Nat) : Option (Nat × Int × Nat) := do
  let op := w >>> 22 % 4
  let vector := w >>> 26 % 2 == 1
  let rn := w >>> 5 % 32
  let scale := w >>> 30
  if w &&& 0x3a000000 == 0x28000000 && op % 2 == 0 then
    guard (w >>> 23 % 4 == 2 && (if vector then scale ≤ 2 else scale == 0 || scale == 2))
    let n := 4 * 2^(if vector then scale else scale/2)
    return (rn,signed (w >>> 15 % 128) 7 * (n : Int),2*n)
  guard (op == 0 || (vector && op == 2))
  let n := if vector && op == 2 then 16 else 2^scale
  if w &&& 0x3b000000 == 0x39000000 then return (rn,((w >>> 10 % 4096)*n : Nat),n)
  guard (w &&& 0x3b000000 == 0x38000000 && w &&& 0x00200c00 == 0)
  return (rn,signed (w >>> 12 % 512) 9,n)

/-- Repeated executions of the same store or BL may choose any of its recovered ranges. -/
inductive Walk (sp frame : Nat) (allowed : List Range) : Mem → Mem → Prop
  | stop (m) : Walk sp frame allowed m m
  | step {r a b c} : r ∈ allowed → Confined sp frame r a b →
      Walk sp frame allowed b c → Walk sp frame allowed a c

theorem walk_intact {sp frame guard : Nat} {allowed : List Range} {a b : Mem}
    (valid : frame ≤ sp) (bounded : 8 ≤ guard ∧ guard ≤ frame)
    (checked : allowed.all (fun r => fits frame r && misses guard r) = true)
    (walk : Walk sp frame allowed a b) : ∀ j, j < 8 → b (sp-guard+j) = a (sp-guard+j) := by
  induction walk with
  | stop => simp
  | @step r a b c member effect rest ih =>
    have good := List.all_eq_true.mp checked r member
    have one : Effects sp frame [r] a b := .next effect (.stop _)
    have same := intact sp frame guard valid bounded one (by simpa using good)
    intro j bound
    exact (ih j bound).trans (same j bound)

def indirectX8 (w fp width : Nat) : Option Range :=
  if w &&& 0xffc003ff == 0xd10003a8 then some ⟨fp + (w >>> 10 % 4096),width⟩ else none

end Norito.Release.UnitGuards
