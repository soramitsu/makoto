import DataErasedPatterns
import DataGoalMeaning

/-! Check the two arithmetic specification bodies against their original
    decoded declarations. Interpretation of the bodies below uses any
    surrounding meaning. The proof covers every singleton argument. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def input := Term.var (.free 0 .MathInt)
private def vars : Env := ⟨[some input],[some input],none,[]⟩

def zigBody : Term :=
  .ite (.bin .ge input (.int 0)) (.bin .mul (.int 2) input)
    (.bin .sub (.bin .mul (.int (-2)) input) (.int 1))

def unzigBody : Term :=
  let half := Term.bin .div input (.int 2)
  .ite (.bin .eq (.bin .mod input (.int 2)) (.int 0)) half (.bin .sub (.neg half) (.int 1))

def definitionAt (p : Program) (i : Nat) (expected : Term) : Bool :=
  p.specFns[i]?.any fun g =>
    decide (g.params = [0] ∧ g.ret = .MathInt ∧ g.requires = [] ∧ g.recursive = false ∧
      render p vars false g.body = some expected)

def definitions (p : Program) := definitionAt p 14 zigBody && definitionAt p 15 unzigBody

variable {p : Program} {i : Nat} {t : Term} [Meaning]

private theorem shown {g : SpecFn} (param : g.params = [0]) (x : Image) :
    Shows p (fun _ => x) vars (.given g [x]) := by
  constructor
  · intro l term slot
    cases l <;> simp [vars] at slot
    subst term
    simp [input,View.given,param]
  · intro l term slot
    cases l <;> simp [vars] at slot
    subst term
    simp [input,View.given,param]
  · simp [vars]
  · simp [vars]

theorem rendered (ok : definitionAt p i t = true) :
    ∃ g, p.specFns[i]? = some g ∧ g.params = [0] ∧ g.ret = .MathInt ∧ g.requires = [] ∧
      g.recursive = false ∧ ∀ x, t.val p (fun _ => x) = mean p (.given g [x]) g.body := by
  obtain ⟨g,idx,checked⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨param,ret,req,rec',body⟩ := of_decide_eq_true checked
  exact ⟨g,idx,param,ret,req,rec',fun x => renders g.body (shown param x) body⟩

def Equation (p : Program) (i : Nat) : Prop :=
  ∃ g, p.specFns[i]? = some g ∧ g.params = [0] ∧ g.ret = .MathInt ∧ g.requires = [] ∧
    g.recursive = false ∧ ∀ x,
      @Meaning.value words i [x] = mean p (.given g [x]) g.body ∧
      (@Meaning.truth words i [x] ↔ (mean p (.given g [x]) g.body).yes)

theorem equations (ok : definitions p = true) : Equation p 14 ∧ Equation p 15 := by
  obtain ⟨left,right⟩ := Bool.and_eq_true _ _ |>.mp ok
  constructor
  · obtain ⟨g,idx,param,ret,req,rec',val⟩ := rendered left
    refine ⟨g,idx,param,ret,req,rec',fun x => ?_⟩
    rw [← val x]
    have e : zigBody.val p (fun _ => x) = Image.int (zig x.num) := by
      simp [zigBody,input,Term.valIte,numeric,zig]
      split <;> rfl
    rw [e]
    exact ⟨rfl,by change False ↔ _; simp [Image.int,Image.yes]⟩
  · obtain ⟨g,idx,param,ret,req,rec',val⟩ := rendered right
    refine ⟨g,idx,param,ret,req,rec',fun x => ?_⟩
    rw [← val x]
    have e : unzigBody.val p (fun _ => x) = Image.int (unzig x.num) := by
      simp [unzigBody,input,Term.valIte,numeric,unzig,Image.int]
      split <;> rfl
    rw [e]
    exact ⟨rfl,by change False ↔ _; simp [Image.int,Image.yes]⟩

#print axioms rendered
#print axioms equations
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
