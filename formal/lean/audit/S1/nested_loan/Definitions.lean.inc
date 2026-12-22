import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

structure m_main.T_Row where
  f_bytes : List Int
  f_flag : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_main.T_Row :=
  ⟨({ f_bytes := ([] : List Int), f_flag := (0 : Int) } : MakotoPkg.m_main.T_Row)⟩

structure m_main.T_Pair where
  f_left : MakotoPkg.m_main.T_Row
  f_right : MakotoPkg.m_main.T_Row
deriving DecidableEq
instance : Inhabited MakotoPkg.m_main.T_Pair :=
  ⟨({ f_left := ({ f_bytes := ([] : List Int), f_flag := (0 : Int) } : MakotoPkg.m_main.T_Row), f_right := ({ f_bytes := ([] : List Int), f_flag := (0 : Int) } : MakotoPkg.m_main.T_Row) } : MakotoPkg.m_main.T_Pair)⟩

end
end MakotoPkg
