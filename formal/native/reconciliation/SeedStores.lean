import SeedProgram
import CaptureEncoding

/-!
For each receipt byte, select the last STUR covering that position.
The final pair store appends the four 64-bit words in q4 and q5 at
byte 122. The six bytes after the hash receive no store.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def hashBits (s : State) : BitVec 256 :=
  (s.v 5).2 ++ (s.v 5).1 ++ (s.v 4).2 ++ (s.v 4).1

-- Select a store, its low or high word and the byte within that word.
private def selectStore (i : Nat) : Option (StoreOp × Nat × Nat) :=
  exports.foldl (fun last op =>
    let off := i - op.start
    if op.start ≤ i ∧ off < op.width then some (op, off / 8 * 8, off % 8)
    else last) none

def delivery (s : State) (i : Nat) : Option Byte :=
  if 122 ≤ i ∧ i < 154 then
    some ((hashBits s).extractLsb' (8*(i-122)) 8)
  else
    match selectStore i with
    | none => none
    | some (op, half, k) => some (lane (op.value s half) k)

/-- Only used within the 154-byte written prefix. -/
def cell (s : State) (i : Nat) : Byte := (delivery s i).getD 0

private def source : Nat → StoreOp × Nat
  | 0 => (.word 20 122, 0)
  | 1 => (.word 21 114, 0)
  | 2 => (.word 23 106, 0)
  | 3 => (.quad 2 98, 0)
  | 4 => (.quad 2 98, 8)
  | 5 => (.word 17 82, 0)
  | 6 => (.word 24 74, 0)
  | 7 => (.word 25 66, 0)
  | 8 => (.quad 2 58, 0)
  | 9 => (.quad 2 58, 8)
  | 10 => (.word 17 42, 0)
  | 11 => (.word 6 34, 0)
  | 12 => (.word 7 26, 0)
  | 13 => (.word 4 18, 0)
  | _ => (.word 5 10, 0)

def slotWord (s : State) (j : Nat) : Word :=
  (source j).1.value s (source j).2

structure Matches (s : State) (r : Receipt) (u : Encoding.Unused) : Prop where
  words : ∀ j, j < 15 → slotWord s j = Encoding.slot r u j
  kind : lane (s.x 19) 0 = Encoding.field r u 120
  flag : lane (s.x 19) 0 = Encoding.field r u 121
  hash : hashBits s = r.hash.getD u.hash

deriving instance DecidableEq for StoreOp

private theorem selected : ∀ j : Fin 15, ∀ k : Fin 8,
    selectStore (j.val*8+k.val) = some ((source j.val).1, (source j.val).2, k.val) := by
  decide +kernel

theorem delivered {s : State} {r : Receipt} {u : Encoding.Unused}
    (m : Matches s r u) (i : Nat) (hi : i < 154) :
    delivery s i = some (Encoding.field r u i) := by
  by_cases small : i < 120
  · have bound : i/8 < 15 := by omega
    have found := selected ⟨i/8, bound⟩ ⟨i%8, by omega⟩
    change selectStore (i/8*8+i%8) = some ((source (i/8)).1, (source (i/8)).2, i%8) at found
    rw [show i/8*8+i%8 = i by omega] at found
    rw [delivery, if_neg (by omega : ¬(122 ≤ i ∧ i < 154)), found, Encoding.field, if_pos small,
      ← m.words _ bound]
    rfl
  by_cases first : i = 120
  · subst i
    exact congrArg some m.kind
  by_cases second : i = 121
  · subst i
    exact congrArg some m.flag
  rw [delivery, if_pos (by omega : 122 ≤ i ∧ i < 154), m.hash,
    Encoding.field, if_neg small, if_neg first, if_neg second]

theorem stored {s : State} {r : Receipt} {u : Encoding.Unused}
    (m : Matches s r u) (i : Nat) (hi : i < 154) :
    cell s i = Encoding.field r u i := by
  rw [cell, delivered m i hi]
  rfl

theorem padding (s : State) (i : Nat) (hi : 154 ≤ i) : delivery s i = none := by
  have late : ∀ op ∈ exports, op.start + op.width ≤ 122 := by decide +kernel
  rw [delivery, if_neg (by omega : ¬(122 ≤ i ∧ i < 154))]
  unfold selectStore
  generalize exports = ops at late ⊢
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    have limit := late op List.mem_cons_self
    rw [List.foldl_cons, if_neg (by omega : ¬(op.start ≤ i ∧ i - op.start < op.width))]
    exact ih fun a h => late a (List.mem_cons_of_mem _ h)

#print axioms stored
#print axioms padding
end NiuePay.A64.Deferred.Capture.Generator
