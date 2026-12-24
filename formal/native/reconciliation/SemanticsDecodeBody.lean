import SemanticsDecodeNames
import InnerCompletion

/-! A projected execution step. No decoder, ordinal, argument list or
exit program is a parameter to the caller of the dispatcher. The execution
runtime can have private state and a live exception payload. -/
namespace NiuePay.SemanticsDecode
open InnerHandlers InnerPaths InnerEntry InnerRealized InnerChain InnerCleanup InnerCompletion
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
noncomputable section

variable {α β : Type}
abbrev Input (α : Type) := Store (World α)
abbrev Answer (α : Type) := Response (World α)

inductive Event (α : Type)
  | early (t : Input α) (decision : Decision)
  | invoked (name : String) (args : List Scalar.Arg) (t : Input α) (answer : Answer α)

structure CPU (α β : Type) where
  sail : String → List Scalar.Arg → Input α → Answer α
  c : Runtime α β
  enter : Input α → β
  invoke : String → List Scalar.Arg → β → β

def specification (m : CPU α β) : Spec α := fun name args input out =>
  out = m.sail name args input

/-- Only the bodies are external. The selection of an unchecked return
and the effects of cleanup use the actual closed graph and exit summaries. -/
structure Implements (m : CPU α β) (target : String) : Prop where
  cleanup : Preserves m.c
  body : Refines m.c (specification m) target
  graph : Tracks m.c target
  preload : ∀ input, m.c.state (m.enter input) = input
  clear : ∀ input, m.c.flag (m.enter input) = false
  calls : ∀ args input, m.c.call target args (m.enter input) (m.invoke target args (m.enter input))

def answer (m : CPU α β) (name : String) (args : List Scalar.Arg) (t : Input α)
    (e : InnerReturns.Exit) (side : Bool) : Answer α :=
  if side then
    let post := m.invoke name args (m.enter t)
    let y := finish m.c e post
    observe m.c y.1 y.2
  else m.sail name args t

open Classical in
def send (m : CPU α β) (a : Environment α) (j : Fin 3909) (t : Input α)
    (i : Nat) (side : Bool) : Option (Event α) :=
  if bound : i < (decoder j).count then
    let site := InnerJoin.lookup (decoder j) ⟨i,bound⟩
    if ok : OperandSites.atCall site a.regs then
      match OperandSites.evaluate site a.regs ok side, InnerExitIndex.exits[(decoder j).offset+i]? with
      | some (.invoke args), some e =>
        some (.invoked (decoder j).target args t (answer m (decoder j).target args t e side))
      | _, _ => none
    else none
  else none

def complete (m : CPU α β) (a : Environment α) (j : Fin 3909) (s : Input α)
    (side : Bool) : Option (Event α) :=
  let step := run a j s side
  match step.2 with
  | .out (.call i) => send m a j step.1 i side
  | other => some (.early step.1 other)

theorem invocation (m : CPU α β) (a : Environment α) (j : Fin 3909) (s t : Input α)
    (i : Nat) (hit : run a j s true = (t,.out (.call i))) (entry : fetch a j)
    (ok : Implements m (decoder j).target) :
    ∃ args, ∀ side, send m a j t i side =
      some (.invoked (decoder j).target args t (m.sail (decoder j).target args t)) := by
  obtain ⟨_,bound,_,admissible,args,e,_,values,exit,after⟩ :=
    completion (β := β) a j s t i hit entry
  have post := after m.c (specification m) ok.cleanup ok.body ok.graph
      _ _ (ok.preload t) (ok.clear t) (ok.calls args t)
  have eq : ∀ side, answer m (decoder j).target args t e side =
      m.sail (decoder j).target args t := by
    intro side
    cases side
    · rfl
    · exact post.2.2
  refine ⟨args,fun side => ?_⟩
  simp only [send,dif_pos bound,dif_pos admissible,values side,exit,eq side]

theorem complete_both (m : CPU α β) (a : Environment α) (j : Fin 3909) (s : Input α)
    (entry : fetch a j) (ok : Implements m (decoder j).target) :
    ∃ out, ∀ side, complete m a j s side = some out := by
  have sameRun : ∀ side, run a j s side = run a j s true := by
    intro side
    cases side
    · exact (same a j s).symm
    · rfl
  obtain ⟨t,d,h⟩ : ∃ t d, run a j s true = (t,d) := ⟨_,_,rfl⟩
  cases d with
  | exception f => exact ⟨.early t (.exception f),fun side => by simp only [complete,sameRun side,h]⟩
  | out exit =>
    cases exit with
    | call i =>
      obtain ⟨args,eq⟩ := invocation m a j s t i h entry ok
      exact ⟨.invoked (decoder j).target args t (m.sail (decoder j).target args t),
        fun side => by simp only [complete,sameRun side,h,eq side]⟩
    | quiet => exact ⟨.early t (.out .quiet),fun side => by simp only [complete,sameRun side,h]⟩
    | assertion => exact ⟨.early t (.out .assertion),fun side => by simp only [complete,sameRun side,h]⟩
    | undefined => exact ⟨.early t (.out .undefined),fun side => by simp only [complete,sameRun side,h]⟩

#print axioms invocation
#print axioms complete_both
end
end NiuePay.SemanticsDecode
