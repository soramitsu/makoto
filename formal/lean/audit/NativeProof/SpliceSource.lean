-- Generated from add_split in np_prepare.mkt on a closed double splice.
import audit.NativeProof.SpliceSelection

namespace NativeProof.SpliceSelection

def production (fs : List Fact) (s : Split) : Bool :=
  decide (Fact.write s ∈ fs) &&
  same fs s.a .zero &&
  linked fs s.b s.c &&
  linked fs s.d (.len s.old) &&
  decide (Fact.le s.a s.b ∈ fs) &&
  decide (Fact.le s.c s.d ∈ fs) &&
  same fs (.len s.left) (.sub s.b s.a) &&
  same fs (.len s.right) (.sub s.d s.c)

theorem production_eq : production = selected := by rfl

end NativeProof.SpliceSelection
