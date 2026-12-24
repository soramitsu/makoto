import OpenBoxes
import OpenBoxesProgram

/-! Mutate the actual discard routine. Its sole box must be dropped
exactly once. All three bodies have contiguous statement indices. -/
namespace Makoto.S1.CoreVC.Native.OpenBoxes.Negative
open Sample
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def discard := (prog.fns[6]?).get (by core_refl)
def drop (n : Nat) : Schema.Stmt := ⟨.Drop ⟨0,[]⟩,n,discard.span⟩
def done (n : Nat) : Schema.Stmt := ⟨.Return none,n,discard.span⟩
def edit (body : List Schema.Stmt) :=
  {prog with fns := prog.fns.set 6 {discard with body := some body}}
def missing := edit [done 0]
def doubled := edit [drop 0,drop 1,done 2]

theorem original : (Linear.interpret (edit [drop 0,done 1])).isSome = true := by core_refl
theorem unbalanced : Linear.interpret missing = none ∧ Linear.interpret doubled = none := by
  constructor <;> core_refl

theorem refuse {k : OpenLoans.Model} {src : List UInt8} {pkg : Published.Package}
    (bad : OpenLoans.Decoded pkg missing ∨ OpenLoans.Decoded pkg doubled) :
    check k src pkg ≠ true := by
  rcases bad with absent|twice
  · exact unsupported absent unbalanced.1
  · exact unsupported twice unbalanced.2

#print axioms original
#print axioms unbalanced
#print axioms refuse
end Makoto.S1.CoreVC.Native.OpenBoxes.Negative
