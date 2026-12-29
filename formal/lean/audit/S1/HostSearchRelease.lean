import HostSearch
import HostDeclared

/-! The search specification table contains a single declaration and no lemmas. -/
namespace Makoto.S1.HostReserve.VC.Package.Search
open Raw.Full.Goal
set_option autoImplicit false

def complete (bytes : List UInt8) : Option Schema.Program := Raw.Full.Goal.Search.verify bytes

private theorem shape {p : Schema.Program} (ok : Raw.Full.Goal.Search.accepts p = true) :
    p.specFns.length = 1 ∧ p.lemmas.length = 0 := by
  simp only [Raw.Full.Goal.Search.accepts,Bool.and_eq_true] at ok
  have recd := ok.1.1.1.1.1.1.1
  unfold Raw.Full.Goal.Search.recognized at recd
  simp only [Bool.and_eq_true] at recd
  obtain ⟨⟨empty,_⟩,ok⟩ := recd
  constructor
  · split at ok
    · simp_all only [List.length_cons,List.length_nil]
    · contradiction
  · simp_all

theorem certified {bytes : List UInt8} {p : Schema.Program} (ok : complete bytes = some p) :
    Certified bytes p := by
  obtain ⟨one,noLemmas⟩ := shape (Raw.Full.Goal.Search.checked ok).2
  obtain ⟨unique,existsModel,proof⟩ := Raw.Full.Goal.Search.certified ok
  refine ⟨unique,existsModel,fun m eqs => ?_⟩
  obtain ⟨spec,examples,_,heap⟩ := proof eqs
  refine ⟨⟨?_,?_,examples⟩,heap⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact spec
  · intro i hi
    omega

end Makoto.S1.HostReserve.VC.Package.Search
