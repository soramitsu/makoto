import ValidatorBridgeJoinRun

/-! Positive and negative controls for a common return after a join. -/
namespace Makoto.S1.ValidatorBridge.Flow.Cases
open Schema Raw
set_option autoImplicit false

private def loc : LocalDecl := ⟨.Temp 0,.Bool,false,true,⟨0,0,0⟩⟩
private def f : Func :=
  ⟨⟨"m","f"⟩,false,false,false,false,[],[],.Bool,[loc],
    [],[],none,[],[],some [],none,false,⟨0,0,0⟩⟩
private def p : Schema.Program := ⟨"p",[],[],[],[],[],[f],[],none⟩
private def edge (b : Bool) : Option Frame := some ⟨⟨[b],[b],[],[],[]⟩,[]⟩
private def read : Block := [⟨.Return (some (.Copy 0)),0,⟨0,0,0⟩⟩]
private def branch : Block := [⟨.If (.Copy 0) read read,0,⟨0,0,0⟩⟩]

theorem bothReady : terminal p f [edge true,none,edge true] branch = true := by cbv

theorem missing : terminal p f [edge true,none,edge false] branch = false ∧
    terminal p f [edge false,edge true] read = false := by cbv

theorem noIncoming : terminal p f [none,none] read = false := by cbv

theorem incomplete : terminal p f [edge true] [] = false ∧
    terminal p f [edge true] [⟨.Break 0,0,⟨0,0,0⟩⟩] = false ∧
    terminal p f [edge true] [⟨.Continue 0,0,⟨0,0,0⟩⟩] = false := by cbv

#print axioms bothReady
#print axioms missing
#print axioms noIncoming
#print axioms incomplete
end Makoto.S1.ValidatorBridge.Flow.Cases
