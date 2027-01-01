import WindowsWorkerEntry

/-! Check the program's spawn and callback targets alongside the typed
    invocation and its nonempty postcondition. Both checks use the very
    same decoded program. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {input : Calls.Oracle}

variable {bs : List UInt8} {entry depth : Nat} {sizes : Sizes} {result : JoinResults}
    {args : List Raw.Full.Value}

def verifyWindows (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) :
    Option (Schema.Program × Nat × JoinResults) := do
  let (p,fid,r) ← verifyPost bs b args input sizes
  guard (Registry.checks p depth && Registry.defined p fid)
  return (p,fid,r)

theorem windowsRun
    (ok : verifyWindows bs depth b args input sizes = some (p,entry,result)) :
    verifyPost bs b args input sizes = some (p,entry,result) ∧
    Registry.check bs depth entry = some p ∧ ∀ seed code, FromEntry p entry b sizes seed code result := by
  simp only [verifyWindows,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,post,_,good,rfl,rfl,rfl⟩ := ok
  refine ⟨post,?_⟩
  simp only [verifyPost,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at post
  obtain ⟨p,entry,_,ran,_,_,_,_,rfl,rfl,rfl⟩ := post
  have checked : Registry.check bs depth entry = some p := by
    simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨_,dec,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩ := ran
    simp only [Registry.check,dec,Option.bind_eq_bind,Option.bind_some,good]
    rfl
  exact ⟨checked,fromEntry ran checked⟩

theorem windowsPromise [Goal.Meaning]
    (ok : verifyWindows bs depth b args input sizes = some (p,entry,result)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    (∀ seed code, FromEntry p entry b sizes seed code result) ∧
    ∃ f, p.fns[entry]? = some f ∧ Ensures p entry f args b result.parent input ∧
      f.ensures ≠ [] ∧ Goal.Promises p f args result.parent.memory.live.store result.parent.value := by
  obtain ⟨post,_,replay⟩ := windowsRun ok
  obtain ⟨unique,root,_,claims⟩ := promised post
  exact ⟨unique,root,replay,claims⟩

#print axioms windowsRun
#print axioms windowsPromise
end Makoto.S1.Cooperative.Network.Typed.Fork
