import ValidatorBridgeLevel

/-! Graph-only controls. The small bodies isolate the edge relation,
    independently of the checks of types, argument counts and effects. -/
namespace Makoto.S1.ValidatorBridge
open Schema Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def stmt (k : StmtKind) : Stmt := ⟨k,0,⟨0,0,0⟩⟩
private def call (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def fork (i : Nat) := stmt (.Spawn 0 i [])
private def lock (i : Nat) := stmt (.WithLock none ⟨0,[]⟩ i [])
private def loop (head body : List Stmt) := stmt (.While head (.Copy 0) [] [] body false)
private def branch (body : List Stmt) := stmt (.If (.Copy 0) [] [stmt (.Switch (.Copy 1) [
  ⟨.None,[]⟩,⟨.Wildcard,body⟩])])

private def function (body : List Stmt) : Func :=
  ⟨⟨"a","f"⟩, false,false,false,false,[],[],.Unit,[],[],[],none,[],[],some body,none,false,⟨0,0,0⟩⟩

private def test (xs : List (List Stmt)) : Schema.Program :=
  ⟨"graph",[],[],[],[],[],xs.map function,[],some 0⟩

theorem self : check (test [[call 0]]) = true := by cbv
theorem mutualCalls : check (test [[call 1],[call 0]]) = false := by cbv
theorem independent : check (test [[],[call 2],[call 1]]) = false := by cbv
theorem finished : check (test [[call 2,call 1,call 2],[call 2],[]]) = true := by cbv

theorem underBranches : check (test [[branch [call 1]],[call 0]]) = false := by cbv
theorem underHead : check (test [[loop [call 1] []],[call 0]]) = false := by cbv
theorem underBody : check (test [[loop [] [call 1]],[call 0]]) = false := by cbv

/-- These distinguish the direction of the validator implication. -/
theorem spawned :
    check (test [[fork 1],[call 0]]) = false ∧ layered (test [[fork 1],[call 0]]) = true := by
  cbv

theorem locked :
    check (test [[call 1],[lock 0]]) = false ∧ layered (test [[call 1],[lock 0]]) = true := by
  cbv

/-- An unknown target is separately an ID error, never evidence of a cycle. -/
theorem outside : check (test [[call 1]]) = true := by cbv

#print axioms independent
#print axioms spawned
#print axioms locked

end Makoto.S1.ValidatorBridge
