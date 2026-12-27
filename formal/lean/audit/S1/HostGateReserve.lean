import HostGateCover
import HostSourceReserve

/-! The allocating judgment requests sufficient-budget success only on
    declarations that must terminate. Keep the safety case for every body. -/
namespace Makoto.S1.HostLive.StaticFlow.GateCover
open Schema Raw Full Goal HostReserve
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} [Meaning]

theorem allGoals (cover : Cover p) (runs : Uniform p) (next : Nat) :
    VC.Package.AllGoals p next := by
  have decl := SourceReserve.declarations cover.ordinary
  intro i f code fn body args legal pre input
  obtain ⟨d,s,n,_,run⟩ := runs i f code fn body args legal pre
  constructor
  · intro b depth obs w
    apply SourceReserve.transfer decl
    exact run input obs w b depth true _ (by simp)
  · intro finite
    refine ⟨d,max s ((n+5)/10),?_⟩
    intro b depth room steps obs w
    apply SourceReserve.transfer decl
    apply run input obs w b depth false
    intro _
    refine ⟨finite,room,?_,?_⟩
    · omega
    · change n ≤ 10*b.steps + 4
      omega

theorem reserve (cover : Cover p) (runs : Uniform p) (next : Nat) :
    VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  have goals := allGoals cover runs next
  exact ⟨goals,VC.Package.equivalent.mp goals⟩

#print axioms reserve
end Makoto.S1.HostLive.StaticFlow.GateCover
