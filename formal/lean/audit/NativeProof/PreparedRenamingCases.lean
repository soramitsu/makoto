import audit.NativeProof.PreparedRenaming

namespace NativeProof.PreparedRenaming.Cases
open MixedDeclarations RawGround

private def src : List Decl := [(41,.int),(8,.prop),(62,.int)]
private def dst : List Decl := [(91,.int),(19,.int)]
private def origin (p : Nat) := if p=0 then 2 else 0
private def table (ds : List Decl) : Table := (MixedDeclarations.initialize ds 0).getD (fun _ => none)

private def claim (x y : Nat) : Raw := .infixOp .ge (.infixOp .sub (.var x) (.var y)) (.int 0)
private def prem (x : Nat) : Raw := .infixOp .ge (.var x) (.int 0)
private def originals : List Raw := [.var 8, prem 41, prem 62]
private def retainedPremises : List Raw := [prem 91, prem 19]

theorem reordered :
    columns src dst origin ∧
    (compare (table src) (table dst) origin 16 (claim 41 62) (claim 19 91)).isSome ∧
    hypotheses (table src) (table dst) origin 16 originals [2,1] retainedPremises := by decide

theorem refused :
    columns src dst (fun _ => 1) = false ∧ columns src dst (fun _ => 17) = false ∧
    (compare (table src) (table dst) origin 16 (claim 41 62) (claim 91 19)).isNone ∧
    (compare (table src) (table dst) origin 16 (prem 42) (prem 19)).isNone ∧
    hypotheses (table src) (table dst) origin 16 originals [1,2] retainedPremises = false ∧
    hypotheses (table src) (table dst) origin 16 originals [2] retainedPremises = false ∧
    hypotheses (table src) (table dst) origin 16 originals [2,99] retainedPremises = false := by decide

end NativeProof.PreparedRenaming.Cases
