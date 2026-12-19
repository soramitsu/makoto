import LinkedMachProof
import ResidualPublicationCode
import SelectorISAProof

/-!
Relate the specialized, store-recording functions to fetches in the
measured Mach-O. A continuation is certified at its precise program
counter. A branch has to supply proofs for both successors, even if
only one successor is reachable for well-formed inputs. The three
loop heads are the only places where a row can hand back control.
-/
namespace NiuePay.A64.Residual.Fetch
open NiuePay.Batch Adaptive Publication
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

abbrev Handler := Physical.Context → LogState → Stores.Result

def cut : Nat → Option Head
  | 84 => some .checked
  | 761 => some .regular
  | 805 => some .mixed
  | _ => none

inductive Op where
  | straight
  | direct (to : Nat)
  | both (to : Nat)
  | ret
  deriving DecidableEq

-- Sign extension expressed by biasing the program counter before
-- subtraction. The extra test excludes truncated negative targets.
def dest (pc bits field : Nat) : Nat :=
  let delta := field % 2^bits
  if delta < 2^(bits-1) then pc+delta
  else if pc+delta < 2^bits then 989 else pc+delta-2^bits

def classify (pc w : Nat) : Op :=
  if w = 0xd65f03c0 then .ret
  else if w / 2^26 = 5 then .direct (dest pc 26 w)
  else if w / 2^19 = 0x6e0 then .both (dest pc 14 (w/32))
  else if w / 2^24 = 0x54 ∧ w / 16 % 2 = 0 ∨ w / 2^25 % 64 = 26 then
    .both (dest pc 19 (w/32))
  else .straight

def fetch (start : Bool) (pc : Nat) : Option (Nat × Op) :=
  if (start || (cut pc).isNone) ∧ (pc < 171 ∨ 749 ≤ pc) then
    Mach.batchWords[pc]?.map fun w => (w, classify pc w)
  else none

theorem instruction {start : Bool} {pc w : Nat} {op : Op}
    (h : fetch start pc = some (w, op)) :
    w = Mach.u32 Mach.image (Mach.batch + 4*pc) ∧ op = classify pc w := by
  unfold fetch at h
  split at h
  · have size : Mach.batchWords.length = 989 := by rfl
    by_cases hi : pc < 989
    · rw [Mach.batchWord pc hi] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, by rw [← h.1, h.2]⟩
    · rw [List.getElem?_eq_none (by omega)] at h
      contradiction
  · contradiction

theorem vectorWords :
    (Mach.batchWords.drop 171).take 578 = Selector.ISA.code := by rfl

theorem vectorResult (kind : Selector.Bytes) :
    (Selector.ISA.run ((Mach.batchWords.drop 171).take 578) kind).map BitVec.toNat =
      some (Selector.changes kind 256) := by
  rw [vectorWords, Selector.ISA.count]

-- Each constructor fixes the continuation as a function, including
-- its effects on the CPU and its ordered ledger writes.
inductive Flow : Bool → Nat → Handler → Prop where
  | stop (pc : Nat) (h : Head) (ok : cut pc = some h) :
      Flow false pc (fun ctx => loop ctx h)
  | linear (start : Bool) (pc w : Nat) {next : Handler}
      (word : fetch start pc = some (w, .straight)) (rest : Flow false (pc+1) next) :
      Flow start pc (fun ctx s => do next ctx (← step ctx s w))
  | goto (start : Bool) (pc w dst : Nat) {yes : Handler}
      (word : fetch start pc = some (w, .direct dst)) (target : Flow false dst yes) :
      Flow start pc (fun ctx s => jump ctx s pc w dst (yes ctx) (fun _ => none))
  | branch (start : Bool) (pc w dst : Nat) {yes no : Handler}
      (word : fetch start pc = some (w, .both dst))
      (target : Flow false dst yes) (fallthrough : Flow false (pc+1) no) :
      Flow start pc (fun ctx s => jump ctx s pc w dst (yes ctx) (no ctx))
  | vector {next : Handler} (code : (Mach.batchWords.drop 171).take 578 = Selector.ISA.code)
      (rest : Flow false 749 next) :
      Flow false 171 (fun ctx s => do next ctx (← sample ctx s))
  | done (word : fetch false 988 = some (0xd65f03c0, .ret)) :
      Flow false 988 (fun ctx s => finish ctx s 0xd65f03c0)

#print axioms instruction
#print axioms vectorWords
#print axioms vectorResult
end NiuePay.A64.Residual.Fetch
