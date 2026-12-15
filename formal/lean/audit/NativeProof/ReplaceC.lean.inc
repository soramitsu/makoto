import SelectedCore

/-!
The linked C code uses a 24-byte descriptor at offset 24 in each
48-byte entry. Assume the checked target ABI, a live aligned array
covering the claimed length, exclusive access to the selected entry,
and separate payload ownership. A C struct assignment transfers the
descriptor value without deallocating the source. General C evaluation
and pointer provenance remain outside this interpretation.
-/
namespace NativeProof.ReplaceC
open GetAllocation (Bytes)
open SearchRead (Chain)

inductive Place where
  | localId (i : Nat)
  | field
  | saved
  deriving DecidableEq

inductive Step where
  | assign (dst src : Place)
  | done (src : Place)

-- Bindings shadow older snapshots of the same C object. The source
-- of every assignment must be initialized before its descriptor is read.
abbrev Env (α : Type) := List (Place × α)

def eval {α : Type} : List Step → Env α → Option (Env α × α)
  | .assign dst src :: rest, s => do
    let value ← s.lookup src
    eval rest ((dst, value) :: s)
  | [.done src], s => do
    let value ← s.lookup src
    return (s, value)
  | _, _ => none

inductive Hit where
  | input
  | zero

inductive Index where
  | checked
  | first

structure Program where
  setter : List Step
  hit : Hit
  index : Index
  forward : List Step

def program : Program := @program@

def swap {α : Type} (p : Program) (old incoming : α) : Option (α × α) := do
  let (final, reply) ← eval p.setter [(.field, old), (.localId 1, incoming)]
  let stored ← final.lookup .field
  return (stored, reply)

-- Parametric in the entire descriptor, so the displaced object remains
-- distinguishable from a replacement containing the same bytes.
theorem transfer {α : Type} (old incoming : α) :
    swap program old incoming = some (incoming, old) := by rfl

def word (n : Nat) := n % 2^64

-- The two arms are intentionally distinct. The generated fallback
-- reduces modulo the length, using a divisor of one for zero length.
def guard (hit : Hit) (length index : Nat) : Nat :=
  let n := word length
  let i := word index
  if i < n then
    match hit with
    | .input => i
    | .zero => 0
  else i % word (n + if n = 0 then 1 else 0)

def position (p : Program) (n i : Nat) : Nat :=
  match p.index with
  | .checked => guard p.hit n i
  | .first => 0

theorem in_range (n i : Nat) (bound : n ≤ WideReserve.slots 48) (valid : i < n) :
    position program n i = i ∧ 48 * i + 24 + 24 ≤ 48 * n ∧ 48 * n < 2^64 := by
  have size : WideReserve.slots 48 * 48 < 2^64 := by decide
  have hn : n < 2^64 := by omega
  have hi := Nat.lt_trans valid hn
  refine ⟨?_, by omega, by omega⟩
  change guard .input n i = i
  simp [guard, word, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi, valid]

theorem fallback (n i : Nat) (len : 0 < n) (past : n ≤ i) (fits : i < 2^64) :
    position program n i = i % n := by
  have hn := Nat.lt_of_le_of_lt past fits
  change guard .input n i = _
  simp [guard, word, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt fits, Nat.not_lt.mpr past, Nat.ne_of_gt len]

-- Indexing the represented entries is defined only when the selected
-- element exists. A missing element here makes no prediction about C.
def run (p : Program) (xs : Chain) (i : Nat) (v : Bytes) : Option (Chain × Bytes) := do
  let j := position p xs.length i
  let e ← xs[j]?
  let (changed, old) ← swap p e.2 v
  let (_, result) ← eval p.forward [(.localId 6, old), (.localId 2, v)]
  return (xs.set j (e.1, changed), result)

def start (xs : Chain) (i : Nat) (v : Bytes) := run program xs i v

private theorem executed (xs : Chain) (i : Nat) (v : Bytes) :
    start xs i v = do
      let j := position program xs.length i
      let e ← xs[j]?
      return (xs.set j (e.1, v), e.2) := by rfl

theorem control (xs : Chain) (i : Nat) (v : Bytes)
    (bound : xs.length ≤ WideReserve.slots 48) (valid : i < xs.length) :
    start xs i v = SelectedCore.replace xs i v := by
  rw [executed, (in_range _ _ bound valid).1, SelectedCore.replace_eq]
  simp [List.modify_eq_set, List.getElem?_eq_getElem valid]

-- With a positive length an out-of-range input can name a real entry.
-- Such a call is outside control's hypotheses.
private def pair : Chain := [([1], [3]), ([5], [7])]

theorem outside :
    start pair 3 [9] = some ([([1], [3]), ([5], [9])], [7]) ∧
    SelectedCore.replace pair 3 [9] = none := by decide +kernel

private def reversed : Program := @reversed@
private def ignored : Program := @ignored@
private def lost : Program := @lost@
private def badGuard : Program := @badGuard@
private def wrongSlot : Program := @wrongSlot@
private def wrongReply : Program := @wrongReply@

theorem changedSwap {α : Type} (old incoming : α) :
    swap reversed old incoming = some (incoming, incoming) ∧
    swap ignored old incoming = some (old, old) ∧
    swap lost old incoming = some (incoming, incoming) := by exact ⟨rfl, rfl, rfl⟩

theorem changedCaller :
    start pair 1 [9] = some ([([1], [3]), ([5], [9])], [7]) ∧
    run badGuard pair 1 [9] = some ([([1], [9]), ([5], [7])], [3]) ∧
    run wrongSlot pair 1 [9] = some ([([1], [9]), ([5], [7])], [3]) ∧
    run wrongReply pair 1 [9] = some ([([1], [3]), ([5], [9])], [9]) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``in_range
  checkNativeProofAxioms ``fallback
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``changedSwap
  checkNativeProofAxioms ``changedCaller

end NativeProof.ReplaceC
