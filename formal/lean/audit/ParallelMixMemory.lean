import Makoto.NativeLoops
import Makoto.Proof.Word
import Lean

namespace Makoto.NativeLoops.MixLanes

abbrev Word := BitVec 64
def unsigned (x : Word) : Int := x.toNat

theorem xor_unsigned (a b : Word) :
    Makoto.bxor 64 false (unsigned a) (unsigned b) = unsigned (a ^^^ b) := by
  simp [Makoto.bxor, Makoto.ofBits, unsigned]

theorem mul_unsigned (a b : Word) :
    (unsigned a * unsigned b) % 18446744073709551616 = unsigned (a * b) := by
  simp [unsigned, BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]

theorem shr_unsigned (a : Word) (k : Nat) :
    unsigned a / (2 ^ k : Nat) = unsigned (a >>> k) := by
  exact Makoto.Word.shr_unsigned a k

def round (x : Word) (k : Nat) : Word :=
  let a := (x ^^^ (x >>> k)) * 13787848793156543929
  let b := (a ^^^ (a >>> 27)) * 10723151780598845931
  b ^^^ (b >>> 31)

def mixAt (x mask : Word) (k : Nat) : Word := round (round (round (round (x ^^^ mask) k) k) k) k

theorem round_unsigned (x : Word) (k : Nat) :
    (let a := Makoto.bxor 64 false (unsigned x) (unsigned x / Makoto.pow2 (k : Int)) *
                13787848793156543929 % 18446744073709551616
     let b := Makoto.bxor 64 false a (a / 134217728) * 10723151780598845931 % 18446744073709551616
     Makoto.bxor 64 false b (b / 2147483648)) = unsigned (round x k) := by
  let a := (x ^^^ (x >>> k)) * (13787848793156543929 : Word)
  let b := (a ^^^ (a >>> 27)) * (10723151780598845931 : Word)
  dsimp only
  have sa : unsigned x / Makoto.pow2 (k : Int) = unsigned (x >>> k) := Makoto.Word.shr_unsigned x k
  have ma : unsigned (x ^^^ (x >>> k)) * 13787848793156543929 % 18446744073709551616 =
      unsigned a := mul_unsigned _ (13787848793156543929 : Word)
  have sb : unsigned a / (134217728 : Int) = unsigned (a >>> 27) := shr_unsigned a 27
  have mb : unsigned (a ^^^ (a >>> 27)) * 10723151780598845931 % 18446744073709551616 =
      unsigned b := mul_unsigned _ (10723151780598845931 : Word)
  have sf : unsigned b / (2147483648 : Int) = unsigned (b >>> 31) := shr_unsigned b 31
  rw [sa, xor_unsigned, ma, sb, xor_unsigned, mb, sf, xor_unsigned]
  rfl

theorem words_of_unsigned {values : List Word} {source : List Int}
    (agree : values.map unsigned = source) : values = source.map (BitVec.ofInt 64) := by
  rw [←agree, List.map_map]
  simp [Function.comp_def, unsigned]

/-- Original iteration indices of a complete group in a bounded callback. -/
def groupIndices (start width : Nat) (fits : start + width ≤ count) : List (Fin count) :=
  List.ofFn (fun j : Fin width => ⟨start + j.val, by have := j.isLt; omega⟩)

private theorem group_unique (start width : Nat) (fits : start + width ≤ count) :
    (groupIndices start width fits).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj order equal
  have same := congrArg Fin.val equal
  simp [groupIndices] at same
  omega

/-- The callback computes all values before its first store. Commit those
values to the corresponding destination words in emitted order. -/
def commit (dst : Nat) (lanes : List (Fin count)) (values : List Word) (mem : Nat → Word) :=
  ((lanes.map (fun i => dst + i.val)).zip values).foldl
    (fun m w a => if a = w.1 then w.2 else m a) mem

/-- The snapshot may alias the destination at the same indices. Under the
emitter's independence condition, the stores agree at every memory address
with reading and writing each original iteration in sequence. -/
theorem stores_eq_sequential {src : Fin arity → Nat} (safe : MultiMap.Independent dst src count)
    (fits : start + width ≤ count) (mem : Nat → Word) (spec : (Fin arity → Word) → Word)
    (values : List Word)
    (valueEq : values = (List.range width).map (fun j => spec (fun k => mem (src k + (start + j))))) :
    commit dst (groupIndices start width fits) values mem =
      (groupIndices start width fits).foldl (MultiMap.step dst src (fun _ => spec)) mem := by
  have inputs : values = (groupIndices start width fits).map (fun i => spec (fun k => mem (src k + i.val))) := by
    rw [valueEq]
    apply List.ext_getElem
    · simp [groupIndices]
    · intro i h g
      simp [groupIndices]
  rw [←MultiMap.batch_eq_sequential safe (fun _ => spec) (group_unique start width fits) mem]
  simp only [commit, inputs, List.zip_map', MultiMap.batch]

/-- The emitted callback handles complete groups of eight, then individual words.
Setting the group count to zero covers the portable callback. -/
theorem callback_indices (count groups : Nat) (fits : groups * 8 ≤ count) :
    (List.range groups).flatMap (fun k => List.range' (k * 8) 8) ++
      List.range' (groups * 8) (count - groups * 8) = List.range count := by
  have bulk (n : Nat) :
      (List.range n).flatMap (fun k => List.range' (k * 8) 8) = List.range' 0 (n * 8) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul]
      simpa using (List.range'_append_1 (s := 0) (m := n*8) (n := 8))
  rw [bulk, List.range_eq_range']
  simpa [Nat.add_sub_of_le fits] using
    (List.range'_append_1 (s := 0) (m := groups*8) (n := count - groups*8))

/-- The bulk guard and increment on the C loop's unsigned counter cannot wrap.
Starting at zero, each successful iteration advances exactly eight words. -/
theorem bulk_advance (count i : Word) (within : i ≤ count) :
    (8 ≤ count - i ↔ i.toNat + 8 ≤ count.toNat) ∧
    (8 ≤ count - i → (i + 8).toNat = i.toNat + 8) := by
  have remaining := BitVec.toNat_sub_of_le within
  have bound := BitVec.le_def.mp within
  have eight : (8 : Word).toNat = 8 := rfl
  have guard : 8 ≤ count - i ↔ i.toNat + 8 ≤ count.toNat := by
    rw [BitVec.le_def, eight, remaining]
    omega
  refine ⟨guard, fun ok => ?_⟩
  have fits := guard.mp ok
  rw [BitVec.toNat_add_of_lt (by rw [eight]; exact Nat.lt_of_le_of_lt fits count.isLt), eight]

theorem tail_advance (count i : Word) (remaining : i < count) :
    (i + 1).toNat = i.toNat + 1 := by
  have fits := Nat.succ_le_of_lt (BitVec.lt_def.mp remaining)
  exact BitVec.toNat_add_of_lt (Nat.lt_of_le_of_lt fits count.isLt)

theorem complete_groups (count : Nat) :
    count / 8 * 8 ≤ count ∧ count - (count / 8 * 8) < 8 := by omega

open Lean in
run_cmd do
  for name in #[``stores_eq_sequential, ``callback_indices, ``bulk_advance,
      ``tail_advance, ``complete_groups] do
    for dep in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "{name} depends on unadmitted assumption {dep}"

end Makoto.NativeLoops.MixLanes
