import WindowsInvocationClaims

/-! Ask the public return generator for one obligation per original
    postcondition of this invocation. Check only that each scalar
    expression is defined, so a supported false clause still produces
    a false obligation. This does not generate a package-wide contract. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def emit (p : Schema.Program) (f : Func) (args : List Raw.Full.Value) (t : Store)
    (x : Raw.Full.Value) (site : Nat) : Option (List Goal.Obligation) := do
  guard (!f.ensures.isEmpty && f.ensures.all fun c =>
    decide (c.prop.ty = .Bool) && (Post.eval p f 64 (view f args t x) c.prop).isSome)
  Goal.promises p f (args.map term) (current t) site (term x) f.ensures

variable {p : Schema.Program} {x : Raw.Full.Value} {args : List Raw.Full.Value}
    {t : Store} {f : Func} {site : Nat} {gs : List Goal.Obligation}

theorem generated (made : emit p f args t x site = some gs) :
    f.ensures ≠ [] ∧
    (∀ c ∈ f.ensures, c.prop.ty = .Bool ∧
      ∃ z, Post.eval p f 64 (view f args t x) c.prop = some z) ∧
    Goal.promises p f (args.map term) (current t) site (term x) f.ensures = some gs := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at made
  obtain ⟨_,⟨ne,known⟩,terms⟩ := made
  exact ⟨fun h => by simp [h] at ne,known,terms⟩

theorem exactPromises [Goal.Meaning] (made : emit p f args t x site = some gs) :
    Post.clauses p f args t x = true ↔ Goal.Promises p f args t x := by
  obtain ⟨ne,known,_⟩ := generated made
  constructor
  · intro ok
    exact (Post.promised ok).2
  · intro yes
    simp only [Post.clauses,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨by simpa using ne,?_⟩
    intro c mem
    obtain ⟨ty,z,computed⟩ := known c mem
    have actual : z.image.yes := by
      rw [Post.sound computed]
      exact yes c mem
    rw [Post.trueImage.mp actual] at computed
    exact ⟨ty,computed⟩

theorem exactValidity [Goal.Meaning] (made : emit p f args t x site = some gs) :
    Post.clauses p f args t x = true ↔ ∀ g ∈ gs, Goal.Obligation.Valid p g :=
  (exactPromises made).trans (promisesIff (generated made).2.2)

theorem emitted (made : emit p f args t x site = some gs)
    (ok : Post.clauses p f args t x = true) :
    gs ≠ [] ∧ gs.length = f.ensures.length ∧ AtEach p (env f args t x) site f.ensures gs ∧
      ∀ [Goal.Meaning], ∀ g ∈ gs, Goal.Obligation.Valid p g := by
  obtain ⟨ne,_,original⟩ := generated made
  obtain ⟨len,indices⟩ := ordered original
  refine ⟨?_,len,indices,by intro m; exact (exactValidity made).mp ok⟩
  intro empty
  rw [empty,List.length_nil] at len
  exact ne (List.length_eq_zero_iff.mp len.symm)

#print axioms generated
#print axioms exactPromises
#print axioms exactValidity
#print axioms emitted
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
