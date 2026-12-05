import Crc64Image

namespace CrcLanes
open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Schedule

/-- Registers are projected to their wire residues in physical lane order.
    The pending bytes are the suffix of the original ABI source loan. -/
inductive Action | hold | load (n : Nat) | merge (n : Nat) | absorb (n : Nat)
  deriving DecidableEq, Inhabited

inductive Step : Action → List Word → List Byte → List Word → List Byte → Prop
  | hold (live tail) : Step .hold live tail live tail
  | load (live tail) (cs : List Chunk) : Step (.load cs.length) live (cs.flatMap Chunk.bytes ++ tail)
      (live ++ cs.map Chunk.residue) tail
  | merge (n) {l r : List Word} (left : l.length = n) (right : r.length = n) (tail) :
      Step (.merge n) (l ++ r) tail (joinLanes n l r) tail
  | absorb (n) {l : List Word} (cs : List Chunk) (left : l.length = n) (right : cs.length = n) (tail) :
      Step (.absorb n) l (cs.flatMap Chunk.bytes ++ tail) (joinLanes n l (cs.map Chunk.residue)) tail

def value (live : List Word) (tail : List Byte) := tail.foldl byteUpdate (ordered 0 live)

theorem preserved {a l t l' t'} (step : Step a l t l' t') : value l' t' = value l t := by
  cases step with
  | hold => rfl
  | load live tail cs =>
    simp only [value, ordered, List.foldl_append]
    rw [← chunks_correct]
    rfl
  | merge n left right tail =>
    simp only [value]
    have joins := joinLanes_correct _ _ _ left right
    rw [joins]
  | absorb n cs left right tail =>
    simp only [value, List.foldl_append, ← chunks_correct]
    rw [joinLanes_correct n _ _ left (by simpa using right)]
    simp [ordered, List.foldl_append]

theorem single (x : Word) : ordered 0 [x] = x := by
  change blocks 1 0 ^^^ x = x
  have h : blocks 1 0 = 0 := by decide +kernel
  rw [h]; exact BitVec.zero_xor

#print axioms preserved
end CrcLanes
