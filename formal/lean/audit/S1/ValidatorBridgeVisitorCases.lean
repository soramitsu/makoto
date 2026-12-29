import ValidatorBridgeLemmas

/-! Executable controls for both visitors. Only the E0910 questions are
    under test. Other validation checks also apply to real declarations. -/
namespace Makoto.S1.ValidatorBridge.Visitor.Controls
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def ghost (kind : GhostKind) : GhostStmt := ⟨kind,0,⟨0,0,0⟩⟩
private def claim : Spec := ⟨.Bool true,.Bool,⟨0,0,0⟩⟩
private def localCall (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def useLemma (i : Nat) := ghost (.LemmaCall i [])

private def function (code : List Stmt) : Func :=
  ⟨⟨"m","f"⟩,false,false,false,false,[],[],.Unit,[],[],[],none,[],[],some code,none,false,⟨0,0,0⟩⟩

private def law (body : List GhostStmt) : Lemma :=
  ⟨⟨"m","p"⟩,[],[],[],[],[],some body,false,⟨0,0,0⟩⟩

private def nest : Stmt := stmt (.While [localCall 2] (.Copy 0) [] []
  [stmt (.If (.Copy 0) [stmt (.Spawn 0 3 [])] [stmt (.Switch (.Copy 0)
    [⟨.None,[localCall 1]⟩,⟨.Wildcard,[stmt (.WithLock none ⟨0,[]⟩ 4 [])]⟩])])] false)

private def proofOf (i : Nat) : GhostStmt :=
  ghost (.AssertForall [] none claim [
    ghost (.If claim [] [ghost (.Match claim [
      ⟨.None,[]⟩,⟨.Wildcard,[ghost (.AssertBy claim [useLemma i])]⟩])])])

private def pair (i : Nat) : Schema.Program :=
  ⟨"p",[],[],[],[],[law [proofOf i],law [useLemma 0]],[function []],[],none⟩

/-- Two advances enter the loop and visit its head before the body. -/
theorem headFirst : (run statements 2 ⟨[],[.block [nest]]⟩).seen = [2] := by cbv

theorem duplicateOrder : row (function [localCall 3,nest,localCall 1]) = [4,3,2,1] := by cbv

theorem ghostExcluded : row (function [stmt (.Ghost (proofOf 5).kind)]) = [] := by cbv

theorem ghostOrder : Ghost.row (law [proofOf 2,useLemma 3,proofOf 1,useLemma 2]) = [3,2,1] := by cbv

theorem direct : Ghost.accepted (pair 0) := by
  constructor <;> rw [Stack.success_iff] <;> cbv

theorem backEdge : Stack.Run (Ghost.table (pair 1)) (Stack.start (Ghost.table (pair 1))) .diagnostic := by
  rw [Stack.diagnostic_iff,← cycle_iff]
  cbv

theorem notCombined : ¬ Ghost.accepted (pair 1) := by
  intro ok
  have : Stack.State.success = .diagnostic := ok.2.deterministic backEdge rfl rfl
  contradiction

#print axioms headFirst
#print axioms duplicateOrder
#print axioms ghostExcluded
#print axioms ghostOrder
#print axioms direct
#print axioms backEdge
#print axioms notCombined
end Makoto.S1.ValidatorBridge.Visitor.Controls
