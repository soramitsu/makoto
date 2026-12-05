namespace Norito.Native.ShaLoans
open Norito.Native.Flow

/-- Recover incoming BL and tail B edges from the literal text words. Internal
backedges of the compressor itself are ordinary local branches. -/
def incoming (lo hi atPC first second packed count : Nat) : List (Nat × Nat) :=
  (List.range count).filterMap fun i => Id.run do
    let pc := atPC + 4*i
    let w := (packed >>> (32*i)) % 2^32
    if w &&& 0x7c000000 != 0x14000000 then return none
    let some dest := target pc (bits w 0 26) 26 | return none
    if (dest == first || dest == second) && (bits w 31 1 == 1 || dest < lo || hi ≤ dest)
      then return some (pc,dest) else return none

inductive FpAction
  | keep
  | write (offset : Int)
  | unknown

def FpAction.apply (act : FpAction) (fp : Option Int) : Option Int :=
  match act with
  | .keep => fp
  | .write k => some k
  | .unknown => none

def FpAction.permits (act : FpAction) (before after : Int) : Prop :=
  match act with
  | .keep => after = before
  | .write k => after = k
  | .unknown => True

def agrees (abstract : Option Int) (actual : Int) := ∀ k, abstract = some k → actual = k

theorem transfer_sound {act : FpAction} {a : Option Int} {before after : Int}
    (valid : agrees a before) (exec : act.permits before after) : agrees (act.apply a) after := by
  cases act <;> simp_all [agrees, FpAction.permits, FpAction.apply]

/-- Offset from the incoming stack pointer. The option records whether the
frame pointer is known on this path. A returned call preserves X29 by the ABI. -/
def frameAction (w depth : Nat) : FpAction := Id.run do
  let rd := bits w 0 5
  let rn := bits w 5 5
  if w &&& 0xffc003ff == 0x910003fd then
    return .write ((bits w 10 12 : Nat) - (depth : Int))
  let group := bits w 25 4
  if group == 10 || group == 11 then return .keep
  if [5,8,9,13].contains group then return (if rd == 29 then .unknown else .keep)
  -- Vector-only data operations in these callers, with no GPR destination.
  if [0x6f00e400,0x4f00e400,0x0f00e400,0x4e000c00,0x4f405400,
      0x4e601c00,0x6ee0b800,0x6ee04400,0x4e006000,0x4ee08400].contains (w &&& 0xffe0fc00)
    then return .keep
  let pair := w &&& 0x3a000000 == 0x28000000
  let indexed := w &&& 0x3b000000 == 0x38000000 &&
    (bits w 21 1 == 0 || bits w 10 2 == 2)
  let scaled := w &&& 0x3b000000 == 0x39000000
  let replicate := w &&& 0xfffffc00 == 0x4d40cc00 -- LD1R without writeback
  if !(pair || indexed || scaled || replicate) then return .unknown
  let wb := (pair && bits w 23 2 % 2 == 1) ||
    (indexed && bits w 21 1 == 0 && bits w 10 2 % 2 == 1)
  let gprLoad := bits w 26 1 == 0 && bits w 22 2 != 0
  if (wb && rn == 29) || (gprLoad && (rd == 29 || (pair && bits w 10 5 == 29))) then
    return .unknown
  return .keep

/-- Both comparisons are part of the invariant. No branch can skip either
argument computation immediately before entering the compressor. -/
def edgeOK (env : Env) (f : Routine) (fp : Nat → Option Int) (calls : List Nat)
    (pair : Nat × Nat) : Bool :=
  let pc := pair.1
  let depth := f.depth pc
  match eval env f.start f.finish pair.2 ⟨pc,depth⟩ with
  | none => false
  | some es => es.all fun e => match e with
    | .localStep next =>
      (fp next.pc == none || (frameAction pair.2 depth).apply (fp pc) == fp next.pc) &&
      (calls.all fun c => !(next.pc == c || next.pc + 4 == c) || pc+4 == next.pc)
    | _ => true

/-- Project a normal machine execution onto the program counter, stack depth
and X29. Unknown writes can assign an arbitrary frame pointer. -/
inductive Reach (env : Env) (f : Routine) : Point → Int → Prop
  | entry (incoming : Int) : Reach env f ⟨f.start,0⟩ incoming
  | next {p d w es q before after} (prior : Reach env f ⟨p,d⟩ before)
      (word : (p,w) ∈ f.code) (decoded : eval env f.start f.finish w ⟨p,d⟩ = some es)
      (edge : Event.localStep q ∈ es) (effect : (frameAction w d).permits before after) :
      Reach env f q after

theorem reach_flow {env f q value} (r : Reach env f q value) : Reachable env f q := by
  induction r with
  | entry => exact .entry
  | next _ word decoded edge _ ih => exact .next ih (.exec word decoded edge)

theorem fp_invariant {env f q x29 fp calls}
    (flow : check env f = true) (init : fp f.start = none)
    (edges : f.code.all (edgeOK env f fp calls) = true)
    (r : Reach env f q x29) : agrees (fp q.pc) x29 := by
  induction r with
  | entry => simp [agrees, init]
  | @next p d w es q before after prior word decoded edge effect ih =>
    have admitted := reachable_admitted flow (reach_flow prior)
    have dep : f.depth p = d := by
      simp [admits] at admitted
      exact admitted.1.2
    have one := List.all_eq_true.mp edges (p,w) word
    simp only [edgeOK, dep, decoded, List.all_eq_true] at one
    have next := one (.localStep q) edge
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at next
    rcases next.1 with forgotten | exactValue
    · simp [agrees, forgotten]
    · rw [← exactValue]
      exact transfer_sound ih effect

theorem depth_invariant {env f p d x29}
    (ok : check env f = true) (r : Reach env f ⟨p,d⟩ x29) : f.depth p = d := by
  have admitted := reachable_admitted ok (reach_flow r)
  simp [admits] at admitted
  exact admitted.1.2

theorem required_predecessor {env f fp calls c p d w es q x29}
    (ok : check env f = true) (edges : f.code.all (edgeOK env f fp calls) = true)
    (site : c ∈ calls) (r : Reach env f ⟨p,d⟩ x29) (word : (p,w) ∈ f.code)
    (decoded : eval env f.start f.finish w ⟨p,d⟩ = some es)
    (edge : Event.localStep q ∈ es) (interior : q.pc = c ∨ q.pc + 4 = c) :
    p + 4 = q.pc := by
  have dep := depth_invariant ok r
  have one := List.all_eq_true.mp edges (p,w) word
  simp only [edgeOK, dep, decoded, List.all_eq_true] at one
  have next := one (.localStep q) edge
  have all := (Bool.and_eq_true_iff.mp next).2
  have this := List.all_eq_true.mp all c site
  rcases interior with h | h <;> simpa [h] using this

/-- Decode the actual 64-bit ADD/SUB immediate to X0 or X1. The resulting
mathematical address is relative to the routine's incoming SP. -/
def argOffset (rd w depth : Nat) (fp : Option Int) : Option Int := do
  let tag := w &&& 0xffc00000
  guard (bits w 0 5 == rd && (tag == 0x91000000 || tag == 0xd1000000))
  let base ← match bits w 5 5 with
    | 31 => some (-(depth : Int))
    | 29 => fp
    | _ => none
  let k : Int := bits w 10 12
  return if tag == 0x91000000 then base+k else base-k

def arguments (pc w0 w1 bl depth dest : Nat) (fp : Option Int) : Option (Int × Int) := do
  guard (bl &&& 0xfc000000 == 0x94000000 && target pc (bits bl 0 26) 26 == some dest)
  return (← argOffset 0 w0 depth fp, ← argOffset 1 w1 depth fp)

def valid (depth : Nat) (s b sz bs : Int) : Prop :=
  -(depth : Int) ≤ s ∧ s+sz ≤ 0 ∧ -(depth : Int) ≤ b ∧ b+bs ≤ 0 ∧
  (s+sz ≤ b ∨ b+bs ≤ s) ∧ s % 8 = 0

instance (depth : Nat) (s b sz bs : Int) : Decidable (valid depth s b sz bs) := by
  unfold valid
  infer_instance

/-- A valid Darwin frame and an aligned incoming SP instantiate these two
nonoverlapping fixed-array loans at every 64-bit stack address. -/
theorem loans {depth : Nat} {s b sz bs top : Int} (ok : valid depth s b sz bs)
    (address : 0 ≤ top - depth ∧ top < 2^64) (aligned : top % 16 = 0) :
    0 ≤ top+s ∧ top+s+sz ≤ top ∧ 0 ≤ top+b ∧ top+b+bs ≤ top ∧
    top+s+sz < 2^64 ∧ top+b+bs < 2^64 ∧
    (top+s+sz ≤ top+b ∨ top+b+bs ≤ top+s) ∧ (top+s) % 8 = 0 := by
  unfold valid at ok
  omega

end Norito.Native.ShaLoans
