import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

structure m_main.T_Point where
  f_x : Int
  f_y : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_main.T_Point :=
  ⟨({ f_x := (0 : Int), f_y := (0 : Int) } : MakotoPkg.m_main.T_Point)⟩

structure m_main.T_Buf where
  f_data : List Int
  f_fill : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_main.T_Buf :=
  ⟨({ f_data := ([] : List Int), f_fill := (0 : Int) } : MakotoPkg.m_main.T_Buf)⟩

inductive m_main.T_Color where
  | v_Red | v_Green | v_Blue
deriving DecidableEq
instance : Inhabited MakotoPkg.m_main.T_Color := ⟨MakotoPkg.m_main.T_Color.v_Red⟩

end
end MakotoPkg
