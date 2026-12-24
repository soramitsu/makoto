import CoreVCNativeReader

/-! Test unsupported input in the executable verifier before any matrix
is supplied. The depth guard and hypotheses have the same force as
the check on the final proposition. -/
namespace Makoto.S1.CoreVC.Native.Verify.Controls
open Bridge
set_option autoImplicit false
set_option maxHeartbeats 5000000

def plan : Plan := ⟨[801,4],8,none,256,4096⟩
def prop : Term := .eq (.var 1) (.decide (.lt (.int (-2)) (.var 0)))
def goal : Goal := ⟨"check","assert",[("x",.int),("b",.bool)],[prop],prop⟩

theorem valid_syntax : (compile plan goal).isSome = true := by decide +kernel

theorem ids :
    (compile {plan with ids := [801,801]} goal).isNone = true ∧
    (compile {plan with ids := [801]} goal).isNone = true ∧
    (compile {plan with ids := [801,4,9]} goal).isNone = true ∧
    (compile plan {goal with claim := .eq (.var 2) (.var 2)}).isNone = true := by decide +kernel

theorem kinds :
    (compile plan {goal with claim := .var 1}).isNone = true ∧
    (compile plan {goal with claim := .eq (.var 0) (.var 1)}).isNone = true ∧
    (compile plan {goal with claim := .eq prop prop}).isNone = true ∧
    (compile plan {goal with claim := .le (.add (.var 1) (.int 1)) (.var 0)}).isNone = true ∧
    (compile plan {goal with hyps := [prop,.int 1,prop]}).isNone = true ∧
    (compile plan {goal with claim := .eq (.var 1) (.decide (.var 1))}).isNone = true ∧
    (compile plan {goal with claim := .not prop}).isNone = true := by decide +kernel

theorem limits :
    (compile {plan with depth := 3} goal).isNone = true ∧
    (compile {plan with depth := 3} {goal with claim := .truth true}).isNone = true ∧
    (compile plan {goal with claim := .lt (.int (-(2^127))) (.int (2^127-1))}).isSome = true ∧
    (compile plan {goal with claim := .lt (.int (-(2^127)-1)) (.int 1)}).isNone = true ∧
    (compile plan {goal with claim := .lt (.int 0) (.int (2^127))}).isNone = true := by decide +kernel

#print axioms valid_syntax
#print axioms ids
#print axioms kinds
#print axioms limits
end Makoto.S1.CoreVC.Native.Verify.Controls
