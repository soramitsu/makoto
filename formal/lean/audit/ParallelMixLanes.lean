import audit.ParallelMixMemory
import MakotoPkg.Defs

namespace Makoto.NativeLoops.MixLanes

abbrev mix (x mask : Word) := mixAt x mask 30

theorem declared_round (x : Word) :
    MakotoPkg.m_main.sf_mix_round (unsigned x) = unsigned (round x 30) :=
  round_unsigned x 30

theorem declared_word (x mask : Word) :
    MakotoPkg.m_main.sf_mix_word (unsigned x) (unsigned mask) = unsigned (mix x mask) := by
  simp only [MakotoPkg.m_main.sf_mix_word, xor_unsigned, declared_round, mix, mixAt]

def declaredMix (x mask : Word) : Word :=
  BitVec.ofInt 64 (MakotoPkg.m_main.sf_mix_word (unsigned x) (unsigned mask))

end Makoto.NativeLoops.MixLanes
