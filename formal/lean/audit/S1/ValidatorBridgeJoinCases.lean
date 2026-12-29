import ValidatorBridgeJoin

/-! Conflicting duplicates, unreachable branches and range endpoints. -/
namespace Makoto.S1.ValidatorBridge.Flow.Cases
open Schema Raw.Full
set_option autoImplicit false

private def q : Place := ⟨0,[.Field 0]⟩
private def one : Init := ⟨[true],[false],[(q,false),(q,true)],[(q,0)],[(q,1),(q,2)]⟩
private def two : Init := ⟨[true],[true],[(q,true)],[(q,1)],[(q,2)]⟩
private def marks : List Bound :=
  [(.Index 2,q,none),(.Range 1 2,q,none),(.Index 1,q,some 8)]

theorem duplicate : (one.merge two).holes = [(q,false)] ∧
    (two.merge one).holes = [(q,true)] ∧
    (Static.merge (Frame.view ⟨one,[]⟩) (Frame.view ⟨two,[]⟩)).holes = [(q,false),(q,true)] := by
  decide

theorem retained : (one.merge two).whole = [true] ∧ (one.merge two).maybe = [true] ∧
    (one.merge two).variants = [] ∧ (one.merge two).lengths = [(q,2)] := by decide

theorem endpoints :
    (Frame.merge ⟨one,marks⟩ ⟨two,marks⟩).view.index = [(.Index 2,q,none),(.Index 1,q,some 8)] ∧
    (Frame.merge ⟨one,marks⟩ ⟨one,[]⟩).view.index = [] := by decide

theorem absent : [none,some one,none,some two,none].foldl join none = some (one.merge two) ∧
    [none,none].foldl join none = none := by decide

#print axioms duplicate
#print axioms retained
#print axioms endpoints
#print axioms absent
end Makoto.S1.ValidatorBridge.Flow.Cases
