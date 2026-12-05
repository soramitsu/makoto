import audit.ParallelMixMemory
import MakotoPkg.Defs

namespace Makoto.NativeLoops.MixLanes

/-- The checked caller passes a u32 whose value is below 64. The emitted C
    masks the capture before each use as a shift count. -/
abbrev mix (x mask : Word) (k : Fin 64) := mixAt x mask (k.val &&& 63)

theorem declared_round (x : Word) (k : Fin 64) :
    MakotoPkg.m_main.sf_mix_round (unsigned x) (k.val : Int) = unsigned (round x k.val) :=
  round_unsigned x k.val

theorem declared_word (x mask : Word) (k : Fin 64) :
    MakotoPkg.m_main.sf_mix_word (unsigned x) (unsigned mask) (k.val : Int) = unsigned (mix x mask k) := by
  have unmask : k.val &&& 63 = k.val := by
    change k.val &&& (2^6 - 1) = k.val
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt k.isLt]
  simp only [MakotoPkg.m_main.sf_mix_word, xor_unsigned, declared_round, mix, unmask, mixAt]

def declaredMix (x mask : Word) (k : Fin 64) : Word :=
  BitVec.ofInt 64 (MakotoPkg.m_main.sf_mix_word (unsigned x) (unsigned mask) (k.val : Int))

end Makoto.NativeLoops.MixLanes
