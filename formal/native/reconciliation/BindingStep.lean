import BindingProgram
import TopComposition

/-! Discharge formation of the two entry environments before assuming
a relation on the remaining instruction bodies. -/
namespace NiuePay.TopControl.Relation
open Dispatch.Binding
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
variable {α β γ : Type} {R : α → β → Prop}

structure BodyDuties (R : α → β → Prop) (left : Execute α) (right : Execute β)
    (externalC : Handler α) (externalS : Handler β) : Prop where
  body : ∀ symbol isa word before after fn args,
    instructionSet symbol = some isa →
    Dispatch.decode false isa word before = (after,.call fn args) →
    ∀ q ∈ candidates isa word, q.handler = fn →
      (q.params.map Formal.sail).Nodup → (q.params.map Formal.c).Nodup →
    ∀ locals frame, loadSail q.params args = some locals → loadC q.params args = some frame →
      Preserved q.params args locals frame →
    ∀ c s, State R c s → c.see = after → Result R (left fn args c) (right fn args s)
  external : ∀ symbol args, instructionSet symbol = none →
    ∀ c s, State R c s → Result R (externalC symbol args c) (externalS symbol args s)

variable {left : Execute α} {right : Execute β} {externalC : Handler α} {externalS : Handler β}

theorem enter (h : BodyDuties R left right externalC externalS) :
    Duties R left right externalC externalS := by
  refine ⟨?_,h.external⟩
  intro symbol isa word before after fn args mode call
  have good := prepared false isa word before
  rw [call] at good
  obtain ⟨q,mem,name,ds,dc,locals,frame,hs,hc,exactness⟩ := good fn args rfl
  exact h.body symbol isa word before after fn args mode call q mem name ds dc
    locals frame hs hc exactness

theorem from_decoders (h : BodyDuties R left right externalC externalS)
    (readC : α → γ) (readS : β → γ) (same : ∀ a b, R a b → readC a = readS b)
    (depth count : Nat) {c s} (start : State R c s) :
    (record (run patched (connected left externalC true) depth .step []) count c).map (observe readC) =
    (record (run sail (connected right externalS false) depth .step []) count s).map (observe readS) :=
  observations (enter h) readC readS same depth count start

#print axioms enter
#print axioms from_decoders
end NiuePay.TopControl.Relation
