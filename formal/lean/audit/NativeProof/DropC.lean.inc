import audit.NativeProof.ByteReserve

/-!
The pinned table destructor visits the live entries of each bucket
before freeing its backing allocation. Record the two descriptor
callbacks in order. Their payload heaps are outside this projection.
-/
namespace NativeProof.DropC
open ByteReserve (Block)

inductive Guard where
  | capacity | length | always

structure Program where
  count : Nat
  firstOnly : Bool
  useCapacity : Bool
  guard : Guard
  reverseFields : Bool
  release : Bool

def program : Program := @program@

abbrev Raw := List UInt8
abbrev Heap := Nat → Option Raw
abbrev Blocks := Fin 4 → Block

inductive Event where
  | fields (first second : Raw)
  | free (name size : Nat)
  deriving DecidableEq, Repr

def indices (p : Program) :=
  ((List.finRange 4).take p.count).map fun i => if p.firstOnly then 0 else i

def entry (reverse : Bool) (data : Raw) (j : Nat) : Event :=
  let part := data.drop (j * 48)
  let key := part.take 24
  let value := (part.drop 24).take 24
  if reverse then .fields value key else .fields key value

def visit (p : Program) (h : Heap) (b : Block) : Option (Heap × List Event) := do
  let used := if p.useCapacity then b.bytes.length else b.len
  let freeIt := match p.guard with
    | .capacity => decide (b.bytes.length ≠ 0)
    | .length => decide (b.len ≠ 0)
    | .always => true
  if used = 0 ∧ freeIt = false then return (h, [])
  let q ← b.ptr
  let data ← h q
  guard (used ≤ data.length ∧ data.length = b.bytes.length)
  let log := (List.range (used / 48)).map (entry p.reverseFields data)
  if freeIt && p.release then
    return (fun j => if j = q then none else h j, log ++ [.free q b.bytes.length])
  return (h, log)

def walk (p : Program) (bs : Blocks) (h : Heap) : List (Fin 4) → Option (Heap × List Event)
  | [] => some (h, [])
  | i :: is => do
    let (mid, log) ← visit p h (bs i)
    let (after, tail) ← walk p bs mid is
    return (after, log ++ tail)

def run (p : Program) (bs : Blocks) (h : Heap) := walk p bs h (indices p)

theorem order : indices program = [0, 1, 2, 3] := by decide

@edits@

-- A spare slot, an empty allocation, a zero-capacity sentinel and
-- two live entries. Use different bytes in each descriptor field.
private def data := List.replicate 24 (1 : UInt8) ++ List.replicate 24 (2 : UInt8)
private def test : Blocks
  | 0 => ⟨some 0, 48, data ++ data⟩
  | 1 => ⟨some 1, 0, data⟩
  | 2 => ⟨some 99, 0, []⟩
  | _ => ⟨some 3, 96, data ++ data⟩

private def heap : Heap := fun q =>
  if i : q < 4 then if q = 2 then none else some (test ⟨q,i⟩).bytes else none

private def observe (p : Program) := (run p test heap).map Prod.snd

theorem changed :
    (observe program).isSome = true ∧
    observe shortArray ≠ observe program ∧ observe firstOnly = none ∧
    observe staleEntry ≠ observe program ∧ observe skipEmpty ≠ observe program ∧
    observe freeSentinel = none ∧ observe swapped ≠ observe program ∧
    observe noFree ≠ observe program := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``changed

end NativeProof.DropC
