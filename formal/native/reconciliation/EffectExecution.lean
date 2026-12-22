import EffectValueRows
import InnerCompletion

/-! The link from reached and supplied calls to projected effects. -/
namespace NiuePay.EffectExecution
open InnerHandlers InnerPaths InnerEntry InnerRealized InnerChain InnerJoin
open InnerCleanup InnerCompletion
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

variable {α β A B S T : Type}

/-- The callee starts with the supplied arguments. Heap, registers, pending
    flag and exception payload may have different representations. Aborts
    and incomplete prefixes do not give successful return observations. -/
structure View (c : Runtime α β) (A B S T : Type) where
  sail : EffectProgram.Model A S
  implementation : EffectProgram.Model B T
  value : B → A
  state : T → S
  models : EffectProgram.Models sail implementation value state
  initial : List Scalar.Arg → Store (World α) → S
  load : List Scalar.Arg → β → T
  loaded : ∀ args b, c.flag b = false → state (load args b) = initial args (c.state b)
  returned : EffectProgram.Result S → Option (Response (World α))
  failure : ∀ s, returned (.abort,s) = none
  decode : EffectProgram.Result T → Option (Response (World α))
  decoded : ∀ r, decode r = returned (EffectProgram.project state r)

variable {c : Runtime α β}

def Meaning (v : View c A B S T) : Spec α := fun name args input out =>
  ∃ p : EffectProgram.Pair, (name,p) ∈ EffectProgram.batches.flatten ∧
    v.returned (EffectProgram.run v.sail p.sail (v.initial args input)) = some out

/-- This remaining obligation concerns only the C extraction and its ABI.
    It does not assume a source result or equality to a Sail execution. -/
def Implements (v : View c A B S T) (name : String) (p : EffectProgram.Pair) : Prop :=
  ∀ args b z, c.flag b = false → c.call name args b z →
    v.decode (EffectProgram.run v.implementation p.c (v.load args b)) = some (result c z)

theorem body (v : View c A B S T) (name : String) (p : EffectProgram.Pair)
    (member : (name,p) ∈ EffectProgram.batches.flatten)
    (abi : Implements v name p) : Refines c (Meaning v) name := by
  intro args pre post clear call
  have h := abi args pre post clear call
  rw [v.decoded,EffectProgram.verified v.models name p member,v.loaded args pre clear] at h
  exact ⟨p,member,h⟩

theorem reached (a : Environment α) (j : Fin 3909) (s t : Store (World α)) (i : Nat)
    (hit : run a j s true = (t,.out (.call i))) (entry : fetch a j)
    (v : View c A B S T) (p : EffectProgram.Pair)
    (member : ((decoder j).target,p) ∈ EffectProgram.batches.flatten)
    (abi : Implements v (decoder j).target p)
    (law : Preserves c) (graph : Tracks c (decoder j).target) :
    run a j s false = (t,.out (.call i)) ∧
    ∃ (bound : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset+i]? = some (tag (decoder j) i) ∧
      ∃ (ok : OperandSites.atCall (lookup (decoder j) ⟨i,bound⟩) a.regs),
        ∃ args e, args.length = (lookup (decoder j) ⟨i,bound⟩).program.2.length ∧
        (∀ side, OperandSites.evaluate (lookup (decoder j) ⟨i,bound⟩) a.regs ok side =
          some (.invoke args)) ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        After c (Meaning v) (decoder j).target args t e := by
  obtain ⟨path,bound,label,ok,args,e,len,agree,exit,k⟩ :=
    completion (β := β) a j s t i hit entry
  exact ⟨path,bound,label,ok,args,e,len,agree,exit,k c _ law (body v _ p member abi) graph⟩

#print axioms body
#print axioms reached
end
end NiuePay.EffectExecution
