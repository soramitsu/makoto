import DropImage

/-!
Check every direct caller of the two linked history drop routines.
A register number in these recipes denotes a callee-saved X register.
The wrapper and recursive inner CALLs are already executed by DropMachine.
-/
namespace NativeProof.DropCallers
open DropCode DropMemory DropMachine DropExecution DropSafety DropImage

structure Site where
  pc : Nat
  prepare : Word
  call : Word
  after : List Word

inductive Route where
  | stack (offset : Nat)
  | wrapper (reg : Nat)
  | direct (before after : Nat)
  | shared (before after : Nat)
  | tail (before after : Nat)
  deriving DecidableEq, Repr

@sites@

def target (pc : Nat) (word : Word) (link : Bool) : Option Nat := do
  guard (word >>> 26 = if link then 0x25 else 0x05)
  relative pc (4 * (word.truncate 26).toInt)

-- MOV X0, Xr with unshifted register and XZR as the first operand.
def argument (word : Word) : Option Nat := do
  guard (word &&& 0xffe0ffff = 0xaa0003e0)
  let r := ((word >>> 16) &&& 31).toNat
  guard (19 ≤ r ∧ r ≤ 28)
  return r

def route (s : Site) : Option Route := do
  let entry ← target s.pc s.call true
  if entry = linked.box then return .wrapper (← argument s.prepare)
  guard (entry = linked.node)
  if s.prepare &&& 0xffc003ff = 0x910003e0 then
    -- ADD X0, SP, #imm12. The following code can drop other objects.
    return .stack ((s.prepare >>> 10) &&& 4095).toNat
  let before ← argument s.prepare
  let [move, a, b, c] := s.after | none
  let saved ← argument move
  if target (s.pc + 8) a true = some linked.stub then return .direct before saved
  if target (s.pc + 8) a false = some sharedPC then
    guard (target sharedPC sharedWord true = some linked.stub)
    return .shared before saved
  -- X0 already holds the argument before the enclosing frame is popped.
  guard (a = 0xa9417bfd ∧ b = 0xa8c24ff4)
  guard (target (s.pc + 16) c false = some linked.stub)
  return .tail before saved

def expected : List (Nat × Route) := [
  (0x100000554, .direct 19 19), (0x10000071c, .direct 23 23),
  (0x1000007dc, .stack 232), (0x100000808, .shared 21 21),
  (0x1000008dc, .direct 20 20), (0x100000e18, .wrapper 23),
  (0x100000e2c, .stack 200), (0x100001024, .direct 21 21),
  (0x100001648, .tail 19 19)]

theorem routes :
    external.mapM (fun s => (route s).map (s.pc, ·)) = some expected ∧
    internal.map (fun p => (p.1, target p.1 p.2 true)) =
      [(linked.box + 20, some linked.node), (linked.node + 68, some linked.node)] := by
  decide +kernel

def owner : Route → Option (Nat × Nat)
  | .direct a b | .shared a b | .tail a b => some (a, b)
  | _ => none

theorem preserved :
    ∀ s ∈ external, ((route s).bind owner).all (fun p => p.1 == p.2) = true := by
  decide +kernel

-- X19, X20, FP and caller pairs are restored by Returns. The other
-- nonvolatile registers are outside the write set of the decoder.
def readSaved (k : Saved) (others : Nat → Nat) (r : Nat) :=
  if r = 19 then k.r19 else if r = 20 then k.r20 else others r

-- Internal return labels are slots. Return addresses below the helper
-- pair use disjoint labels, since they cannot be internal destinations.
def callerLink (pc : Nat) := 64 + (pc + 4)

theorem externalLabels :
    ∀ s ∈ external, s.pc + 4 < linked.box ∧ 58 < callerLink s.pc ∧
      callerLink s.pc - 64 = s.pc + 4 := by decide +kernel

-- A node call from any of the six owning continuations leaves its root
-- live. Their final free then consumes exactly that root. The argument
-- registers before and after the call are decoded independently.
theorem callerRelease (s : Site) (site : s ∈ external) (a b : Nat)
    (plan : (route s).bind owner = some (a, b))
    (w : World) (n : Node) (ns : List Node) (frame : List Block)
    (owned : Owned w.mem (n :: ns) frame) (k : Saved) (other : Nat → Nat) (tmp : Nat)
    (arg : readSaved k other a = n.ptr)
    (room : StackOK k.sp (peakBytes false (n :: ns)) (allocations (n :: ns) ++ frame)) :
    Returns linked w false (n :: ns) frame k tmp (callerLink s.pc)
      (peakBytes false (n :: ns)) (frees (nodeEvents n ns)) ∧
    Safe w.mem (allocations (n :: ns)) (nodeEvents n ns ++ [.free (readSaved k other b)]) frame := by
  have same := preserved s site
  rw [plan] at same
  have eq : a = b := by simpa using same
  subst b
  rw [arg]
  exact ⟨anyChain w false (n :: ns) frame owned (.inr (by simp)) k tmp (callerLink s.pc) room,
    boxSafe owned⟩

-- Restoring a different callee-saved register before free can preserve
-- every control target and still change the allocation being freed.
theorem wrongOwner :
    ((external[0]?.bind fun s => route { s with after := s.after.set 0 0xaa1403e0 }).bind owner) =
      some (19, 20) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``routes
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``externalLabels
  checkNativeProofAxioms ``callerRelease
  checkNativeProofAxioms ``wrongOwner

end NativeProof.DropCallers
