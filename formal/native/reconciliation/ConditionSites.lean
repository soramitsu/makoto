import ConditionProof
import EffectTrajectory

/-! Substitute the body computations for all reached conditional
branches, conditional selects and conditional compares. The retail
machine refuses encodings outside its six supported condition codes.
ConditionProof separately checks the other ten. -/
namespace NiuePay.Condition
open Trajectory.Dispatch (Origin)
open RetailDecode (Registers Memory Effect putX xreg cut)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def enabled (d : Nat) : Bool := [0,1,2,3,8,9].contains d

def checkFlags (o : Origin) (f d : Nat) : Option Bool :=
  if enabled d then
    execute (match o with | .sail => sail | .generated => generated) (f%16) d
  else none

theorem restricted : ∀ f d : Fin 16,
    (if enabled d then some (model f d) else none) = RetailDecode.condition f d := by decide +kernel

theorem low (f d : Nat) :
    RetailDecode.condition (f%16) d = RetailDecode.condition f d := by
  have z : (f%16).testBit 2 = f.testBit 2 := by
    change (f%2^4).testBit 2 = _
    rw [Nat.testBit_mod_two_pow]
    rfl
  have c : (f%16).testBit 1 = f.testBit 1 := by
    change (f%2^4).testBit 1 = _
    rw [Nat.testBit_mod_two_pow]
    rfl
  simp only [RetailDecode.condition,z,c]

theorem flagsEq (o : Origin) (f d : Nat) :
    checkFlags o f d = SailControl.holds f d := by
  rw [← SailControl.condition,← low]
  by_cases small : d < 16
  · have fit : f%16 < 16 := Nat.mod_lt _ (by decide)
    rw [← restricted ⟨_,fit⟩ ⟨_,small⟩]
    obtain ⟨a,b⟩ := agreement fit small
    cases o <;> simp only [checkFlags,a,b]
  · have disabled : enabled d = false := by
      simp [enabled]
      omega
    simp only [checkFlags,disabled,Bool.false_eq_true,if_false]
    unfold RetailDecode.condition
    dsimp only
    split <;> first | omega | rfl

def issue (o : Origin) (r : Registers) (m : Memory) (pc : Nat) : Body.Action → Option Effect
  | .branch (.flags addr d) => do
      let take ← checkFlags o (r 32) d
      return ⟨if take then addr else (pc+4)%2^64, [], none⟩
  | .scalar (.csinc dst n k d wide) => do
      let take ← checkFlags o (r 32) d
      let width := if wide then 64 else 32
      let v := if take then xreg r n else xreg r k + 1
      return ⟨cut (pc+4) 64, putX dst (cut v width), none⟩
  | .scalar (.ccmp flags n d k imm wide) => do
      let take ← checkFlags o (r 32) d
      let bits ← if take then do
        let z ← CarryBody.alu o wide (xreg r n) (if imm then k else xreg r k) 1 true
        pure z.2
      else pure flags
      return ⟨cut (pc+4) 64, [(32,bits)], none⟩
  | a => Body.verifiedIssue o r m pc a

theorem issued (o : Origin) (r : Registers) (m : Memory) (pc : Nat) :
    issue o r m pc = Body.verifiedIssue o r m pc := by
  funext a
  cases a with
  | branch p =>
    cases p with
    | flags addr d =>
      simp only [issue,flagsEq,Body.verifiedIssue,Body.issue,SailControl.effect]
    | _ => rfl
  | scalar p =>
    cases p with
    | csinc dst n k d wide =>
      simp only [issue,flagsEq,Body.verifiedIssue,Body.issue,SailScalar.writes]
      cases SailControl.holds (r 32) d <;> rfl
    | ccmp f n d k imm wide =>
      simp only [issue,flagsEq,Body.verifiedIssue,Body.issue,SailScalar.writes,
        CarryBody.aluEq _ _ _ _ 1 _ (by decide)]
      cases SailControl.holds (r 32) d with
      | none => rfl
      | some take => cases take <;> rfl
    | _ => rfl
  | _ => rfl

#print axioms restricted
#print axioms low
#print axioms flagsEq
#print axioms issued
end NiuePay.Condition
