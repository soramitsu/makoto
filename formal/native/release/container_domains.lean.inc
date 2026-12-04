import Lean

def targetAt (code : Array Nat) (base idx : Nat) (tail : Bool) : Option Nat := do
  let w ← code[idx]?
  if w >>> 26 != (if tail then 5 else 37) then none else
    let imm : Nat := w % 2^26
    let off : Int := if imm < 2^25 then (imm : Int) else (imm : Int)-2^26
    let address := (base : Int) + 4*(idx : Int) + 4*off
    if address < 0 then none else some address.toNat

def frameSize (w : Nat) : Option Nat :=
  if w &&& 0xffc003ff == 0xd10003ff then some ((w >>> 10) % 4096) else none

def resultSlot (frame offset : Nat) : Bool :=
  frame % 16 == 0 && offset % 8 == 0 && offset+24 ≤ frame

theorem privateSlot (sp frame offset : Nat) (valid : resultSlot frame offset = true)
    (stack : frame ≤ sp ∧ sp < 2^64 ∧ sp % 16 = 0) :
    (sp-frame+offset) % 8 = 0 ∧ sp-frame ≤ sp-frame+offset ∧
      sp-frame+offset+24 ≤ sp ∧ sp-frame+offset+24 < 2^64 := by
  simp only [resultSlot, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
  omega

-- The actual basic blocks after a previously proved get_prefix return.
-- map: LDRB tag; CBZ; LDP count,next; SUB room; CMP count,room; B.HI reject;
-- ADD accepted end; private result setup and ABI arguments to second prefix.
def mapGuard : List Nat :=
  [0x394023e8,0x340003e8,0xa9416be8,0xcb1a0289,0xeb09011f,0x54000368,
   0x8b080355,0x910023e8,0xaa1703e0,0xaa1503e1,0xaa1403e2,0xaa1603e3]
-- text: the CCMP when the prefix tag is zero installs C=1,Z=0, forcing the
-- rejecting arm instead of the B.LS accepted path. X20 and X21 are exactly
-- the text start and its checked end passed in X1 and X2.
def textGuard : List Nat :=
  [0x394063e9,0xa94253e8,0xcb1402aa,0x7100013f,0xfa4a1102,0x54000109,
   0xa9007e7f,0xf9000a7f,0xa9457bfd,0xa9444ff4,0xa94357f6,0x910183ff,
   0xd65f03c0,0x8b080295,0x910003e0,0xaa1403e1,0xaa1503e2]

def matchesBefore (code : Array Nat) (idx : Nat) (block : List Nat) : Bool :=
  block.length ≤ idx && (code.extract (idx-block.length) idx).toList == block

def PrefixPost (pos next stop size : Nat) : Prop :=
  pos < next ∧ next ≤ stop ∧ stop ≤ size ∧ size < 2^64

def handoff (next count stop : Nat) : Option Nat :=
  if count ≤ stop-next then some (next+count) else none

theorem nestedDomain (pos next count stop size : Nat) (h : PrefixPost pos next stop size) :
    ∀ final, handoff next count stop = some final →
      next ≤ final ∧ final ≤ stop ∧ final ≤ size ∧ final < 2^64 := by
  intro final he
  unfold handoff at he
  split at he <;> simp_all [PrefixPost]
  omega

theorem tagDomain (pos stop size : Nat) (h : pos < stop ∧ stop ≤ size ∧ size < 2^64) :
    pos+1 ≤ stop ∧ pos+1 < 2^64 := by omega


-- Execute the tested block on its scalar register projection. Loads and
-- pointer/register provenance are checked by the whole-function lifter.
-- Distinguish an unsupported block from its legitimate rejection outcome.
def runGuard (code : Array Nat) (idx : Nat) (text valid : Bool)
    (next count stop : Nat) : Option (Option Nat) :=
  if !matchesBefore code idx (if text then textGuard else mapGuard) then none
  else if !valid then some none
  else
    let room := (stop + 2^64 - next) % 2^64
    if count ≤ room then some (some ((next+count) % 2^64)) else some none

theorem guardDomain (code : Array Nat) (idx : Nat) (text valid : Bool)
    (pos next count stop size : Nat)
    (shape : matchesBefore code idx (if text then textGuard else mapGuard) = true)
    (fromPrefix : valid = true → PrefixPost pos next stop size) :
    runGuard code idx text valid next count stop =
      some (if valid then handoff next count stop else none) ∧
    (∀ final, runGuard code idx text valid next count stop = some (some final) →
      next ≤ final ∧ final ≤ stop ∧ final ≤ size ∧ final < 2^64) := by
  cases valid with
  | false => simp [runGuard, shape]
  | true =>
    have bounds := fromPrefix rfl
    have h := bounds
    unfold PrefixPost at h
    have room : (stop + 2^64-next)%2^64 = stop-next := by omega
    have effect : runGuard code idx text true next count stop = some (handoff next count stop) := by
      simp [runGuard, shape, room, handoff]
      split <;> simp_all <;> omega
    constructor
    · simpa using effect
    · intro final accepted
      rw [effect] at accepted
      exact nestedDomain pos next count stop size bounds final (Option.some.inj accepted)
