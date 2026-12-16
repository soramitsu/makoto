import audit.NativeProof.AxiomCheck

/-!
Offsets are relative to the linked entry point. The loader supplies the
little-endian instruction words, not the disassembler's interpretation.
At BL to show, assume a normal return with W0 the Boolean reply. At BL
to drop, assume a normal return with X19 and SP preserved. The first
failure stops here at the cleanup block. The other failures are tracked
as far as the status register at the shared epilogue.
-/
namespace NativeProof.ReadSites

abbrev Word := BitVec 32

@image@

def reg (b : Bool) : Word := if b then 1 else 0

-- No PC wraps occur in these in-image relative branches.
def transfer (pc : Int) (w : Word) (link : Bool) : Option Int :=
  if w >>> 26 = (if link then 0x25 else 0x05) then
    some (pc + 4 * (w.truncate 26).toInt)
  else none

-- MOVZ W2, #imm16, with no shift, then BL show.
def call (pc : Int) (arg jump : Word) : Option Word :=
  if arg &&& 0xffe0001f = 0x52800002 ∧ transfer pc jump true = some showOffset then
    some ((arg >>> 5) &&& 0xffff)
  else none

-- Test bit zero of W0 and branch on zero or nonzero. Preserve the
-- signed 14-bit displacement, including the backwards first branch.
def guardPC (pc : Int) (w value : Word) : Option Int :=
  if w &&& 0xfef8001f = 0x36000000 then
    let take := value.getLsbD 0 == w.getLsbD 24
    let delta := ((w >>> 5).truncate 14).toInt
    some (pc + if take then 4 * delta else 4)
  else none

def guarded (pc : Int) (words : List Word) (ok : Bool) : Option (Word × Int) := do
  let [arg, jump, test] := words | none
  return (← call pc arg jump, ← guardPC (pc + 4) test (reg ok))

-- ADD X0, SP, #96 and BL drop. Only the normal-return path is modeled.
def drops (pc : Int) (arg jump : Word) : Prop :=
  arg = 0x910183e0 ∧ transfer pc jump true = some dropOffset

instance (pc : Int) (arg jump : Word) : Decidable (drops pc arg jump) := by
  unfold drops
  infer_instance

def middle (words : List Word) (ok : Bool) : Option (Word × Int × Option Word) := do
  let (expect, next) ← guarded 0x2a8 words ok
  if next = 0x4c0 then
    let [arg, jump, back] := cleanup | none
    guard (drops (next + 4) arg jump)
    let status ← transfer (next + 8) back false
    guard (status = 0xb0 ∧ failure = 0x52800020) -- MOVZ W0, #1
    return (expect, status + 4, some 1)
  else
    return (expect, next, none)

def finalRead (words : List Word) (ok : Bool) : Option (Word × Int × Word) := do
  let [arg, jump, inv, address, dropCall, restore, back] := words | none
  let expect ← call 0x44c arg jump
  guard (inv = 0x52000013) -- EOR W19, W0, #1
  let saved := reg ok ^^^ 1
  guard (drops 0x458 address dropCall)
  guard (restore = 0xaa1303e0) -- MOV X0, X19
  return (expect, ← transfer 0x460 back false, saved)

theorem allReads (ok : Bool) :
    guarded 0xe4 first ok = some (1, if ok then 0xec else 0x90) ∧
    middle second ok = some (0, if ok then (0x2b0, none) else (0xb4, some 1)) ∧
    finalRead lastRead ok = some (1, 0xb4, if ok then 0 else 1) := by
  cases ok <;> decide

-- Flipping just the branch sense lets a failed read proceed to undo.
def inverted : List Word := second.modify 2 (fun w => w ^^^ 0x01000000)

theorem spuriousContinuation :
    middle inverted false = some (0, 0x2b0, none) ∧
    middle inverted true = some (0, 0xb4, some 1) := by decide

run_cmd do
  checkNativeProofAxioms ``allReads
  checkNativeProofAxioms ``spuriousContinuation

end NativeProof.ReadSites
