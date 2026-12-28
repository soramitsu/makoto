import DataPackageLaws

/-! Kernel controls for the extra questions introduced at a lemma call. -/
namespace Makoto.S1.Raw.Full.Goal.Law.Cases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

private def sp : Span := ⟨0,0,0⟩
private def u : Ty := .Int .U32
private def localAt (i : Nat) : Spec := ⟨.Local i,u,sp⟩
private def decl : LocalDecl := ⟨.Source "a" 0,u,false,false,sp⟩
private def fn (op : MachineOp) : SpecFn :=
  ⟨⟨"test","toggle"⟩,[0,1],[decl,decl],u,[],[],
    ⟨.Machine op .U32 [localAt 0,localAt 1],u,sp⟩,false,false,false,sp⟩
private def p : Program := ⟨"test",["x.mkt"],[],[],[fn .BitXor],[],[],[],none⟩
private def x : Var := ⟨0,u,.version 0 0⟩
private def a : Term := .var x.name
private def goal : Obligation :=
  ⟨some 5,.lemmaLaw,[x],[a.range .U32],toggleClaim a 0 255⟩

theorem verified :
    grounded p id = true ∧ accepts p goal = true ∧
    @Obligation.Valid (meaning p id) p goal := by
  have ready : grounded p id = true := by cbv
  have ok : accepts p goal = true := by cbv
  exact ⟨ready,ok,@valid p (meaning p id) goal (meaningFollows ready) ok⟩

theorem changed :
    accepts {p with specFns := [fn .BitAnd]} goal = false ∧
    accepts {p with specFns := [{fn .BitXor with params := [1,0]}]} goal = false ∧
    accepts {p with specFns := []} goal = false ∧
    accepts p {goal with cls := .assertion} = false ∧
    accepts p {goal with binders := []} = false ∧
    accepts p {goal with hyps := []} = false ∧
    accepts p {goal with claim := (Term.app 0 (.cons (.app 0 (.cons a (.cons (.int 254) .nil)))
      (.cons (.int 255) .nil))).eq a} = false := by
  cbv

private def lemmaDecl : Lemma :=
  ⟨⟨"test","false"⟩,[0],[decl],[],[⟨⟨.Bool false,.Bool,sp⟩,.Inline,sp⟩],[],some [],false,sp⟩
private def withLemma (l : Lemma) : Program := {p with lemmas := [l]}
private def state : Sym := {cur := [some a],binders := [x]}
private def caller : Func :=
  ⟨⟨"test","call"⟩,false,false,false,false,[],[⟨0,.Value⟩],.Unit,[decl],
    [],[],none,[],[],some [],none,false,sp⟩
private def run (l : Lemma) (args : List Spec) :=
  simple (withLemma l) caller [] 5 1 [1] state (.Ghost (.LemmaCall 0 args))

/-- Even the first false conclusion must be proved without itself as a premise. -/
theorem fresh :
    ((run lemmaDecl [localAt 0]).map fun o =>
      o.goals.map fun g => (g.cls,g.hyps,accepts (withLemma lemmaDecl) g)) =
      some [(.lemmaLaw,[],false)] := by cbv

theorem malformed :
    run {lemmaDecl with body := none} [localAt 0] = none ∧
    run lemmaDecl [] = none ∧ run lemmaDecl [localAt 0,localAt 0] = none ∧
    run {lemmaDecl with params := [1]} [localAt 0] = none ∧
    run {lemmaDecl with params := [0,0]} [localAt 0,localAt 0] = none ∧
    run lemmaDecl [localAt 1] = none := by cbv

#print axioms verified
#print axioms changed
#print axioms fresh
#print axioms malformed
end Makoto.S1.Raw.Full.Goal.Law.Cases
