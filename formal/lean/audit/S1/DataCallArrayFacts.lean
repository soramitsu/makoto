import DataCallStoreFacts

/-! Symbolic goals use loose binder types, so an array declaration alone
    does not determine the length of its logical value. Generate one
    equality per supported fixed array from the caller's layout. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def typeFact (p : Program) (x : LocalDecl × Nat) : Option Term :=
  match x.1.ty with
  | .Array t n =>
    if supported p t then some (.bin .eq (.len (.var (.free x.2 (.Array t n)))) (.int n))
    else none
  | _ => none

def typeFacts (p : Program) (f : Func) : List Term :=
  f.locals.zipIdx.filterMap (typeFact p)

variable [Meaning] {p : Program} {f : Func} {s : Store} {st : Static.St}
    {t : Ty} {n : Nat} {ρ : Valuation} {arg : Term}

theorem lengthFact (fit : Fit p true (.Array t n) (arg.val p ρ)) :
    (Term.bin .eq (.len arg) (.int n)).holds p ρ := by
  rw [Term.holdsEq]
  change Image.int (arg.val p ρ).children.length = Image.int n
  generalize arg.val p ρ = d at *
  cases fit with
  | list len _ => rw [← len rfl]; rfl

theorem knownFacts (model : Static.Models p f st s) (args : List Arg) :
    ∀ h ∈ typeFacts p f, h.holds p (valuation f s args) := by
  intro h mem
  obtain ⟨⟨d,i⟩,hit,eq⟩ := List.mem_filterMap.mp mem
  have decl : f.locals[i]? = some d := List.mem_zipIdx_iff_getElem?.mp hit
  unfold typeFact at eq
  split at eq <;> try contradiction
  rename_i t n ty
  split at eq <;> try contradiction
  rename_i supportedT
  cases eq
  change d.ty = .Array t n at ty
  have ok : supported p d.ty = true := by rw [ty]; exact supportedT
  obtain ⟨_,_,fit,_⟩ := actual (args := args) model decl ok
  rw [ty] at fit
  exact lengthFact fit

#print axioms lengthFact
#print axioms knownFacts
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
