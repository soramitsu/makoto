import InnerCleanup
import ExitIndex

/-! Factor each remaining execution proof at its own target. Call
selection, operand availability, and return processing stay outside
the callee's transfer specification. -/
namespace NiuePay.InnerCompletion
open InnerHandlers InnerPaths InnerEntry InnerRealized InnerChain InnerJoin
open InnerCleanup
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

variable {α β : Type}

abbrev Spec (α : Type) :=
  String → List Scalar.Arg → Store (World α) → Response (World α) → Prop

/-- A relation permits multiple Sail results for a single input.
    The contract only concerns the selected body, before return cleanup. -/
def Refines (c : Runtime α β) (spec : Spec α) (target : String) : Prop :=
  ∀ args pre post, c.flag pre = false → c.call target args pre post →
    spec target args (c.state pre) (result c post)

/-- Relate execution of a body in the closed footprint to the generated
call graph. A body with no such entry has no run premise. -/
def Tracks (c : Runtime α β) (target : String) : Prop :=
  ∀ args pre post, c.call target args pre post → ∀ i,
    InnerExitIndex.names[i]? = some target →
    InnerReturns.Run InnerReturns.closed c.externalStep i (c.flag pre) (c.flag post)

def After (c : Runtime α β) (spec : Spec α) (target : String) (args : List Scalar.Arg)
    (input : Store (World α)) (e : InnerReturns.Exit) : Prop :=
  ∀ pre post, c.state pre = input → c.flag pre = false → c.call target args pre post →
    let y := finish c e post
    y.1 = c.flag y.2 ∧ y.1 = c.flag post ∧
    spec target args input (observe c y.1 y.2)

theorem suffix (c : Runtime α β) (law : Preserves c) (spec : Spec α)
    (target : String) (body : Refines c spec target) (graph : Tracks c target)
    (args : List Scalar.Arg) (input : Store (World α)) (e : InnerReturns.Exit)
    (member : e ∈ InnerReturns.summaries)
    (key : ∀ i, e.mode = .inr i → InnerExitIndex.names[i]? = some target) :
    After c spec target args input e := by
  intro pre post state clear call
  subst input
  have h := resume_exact c law e member post (fun i mode => by
    have selected := graph _ _ _ call i (key i mode)
    rwa [clear] at selected)
  exact ⟨h.1,h.2.1,by rw [h.2.2]; exact body _ _ _ clear call⟩

/-- The assumptions on c are needed only for the invocation's target.
    None of them supplies the operands, the caller label or a proof that
    an unchecked callee leaves the flag clear. -/
theorem completion (a : Environment α) (j : Fin 3909)
    (s t : Store (World α)) (i : Nat)
    (hit : run a j s true = (t,.out (.call i))) (entry : fetch a j) :
    run a j s false = (t,.out (.call i)) ∧
    ∃ (bound : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset+i]? = some (tag (decoder j) i) ∧
      ∃ (ok : OperandSites.atCall (lookup (decoder j) ⟨i,bound⟩) a.regs),
        ∃ args e, args.length = (lookup (decoder j) ⟨i,bound⟩).program.2.length ∧
        (∀ side, OperandSites.evaluate (lookup (decoder j) ⟨i,bound⟩) a.regs ok side =
          some (.invoke args)) ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        ∀ (c : Runtime α β) (spec : Spec α), Preserves c →
          Refines c spec (decoder j).target → Tracks c (decoder j).target →
          After c spec (decoder j).target args t e := by
  obtain ⟨path,bound,label,ok,args,len,values⟩ := InnerInvocation.arguments a j s t i hit entry
  obtain ⟨e,atExit,member,mode⟩ := InnerExitIndex.lookup _ _ label
  refine ⟨path,bound,label,ok,args,e,len,values,atExit,?_⟩
  intro c spec law body graph
  exact suffix c law spec _ body graph args t e member mode

#print axioms suffix
#print axioms completion
end
end NiuePay.InnerCompletion
