import WindowsPreludeTypedBody

/-! Both outcomes come from the decoded entry, including the same
    exact prefix and the same transfer of arguments to the worker. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def execute (k : Nat) (bs : List UInt8) (q : Invocation.Request) :
    Option (Schema.Program × Nat × Tape × JoinResults × Invocation.Denial) := do
  let p ← Raw.decodeAll bs
  let entry ← p.entry
  guard (Registry.checks p q.depth && Registry.defined p entry)
  let pair ← atEntry k p entry q
  return (p,entry,pair)

variable {bs : List UInt8} {k entry : Nat} {q : Invocation.Request} {p : Schema.Program}
    {early : Tape} {r : JoinResults} {no : Invocation.Denial}

theorem exposed :
    execute k bs q = some (p,entry,early,r,no) ↔
    Raw.decodeAll bs = some p ∧ p.entry = some entry ∧
    (Registry.checks p q.depth && Registry.defined p entry) = true ∧
    atEntry k p entry q = some (early,r,no) := by
  simp only [execute,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,dec,_,root,_,ready,_,ran,rfl,rfl,rfl⟩
    exact ⟨dec,root,ready,ran⟩
  · rintro ⟨dec,root,ready,ran⟩
    exact ⟨p,dec,entry,root,(),ready,_,ran,rfl,rfl,rfl⟩

theorem evaluated (ok : execute k bs q = some (p,entry,early,r,no)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ p.entry = some entry ∧
    p.fns[entry]? = some no.caller ∧
    ∀ seed code, Recovery p entry q.budget seed code early 0 no := by
  obtain ⟨dec,root,_,ran⟩ := exposed.mp ok
  obtain ⟨called,_,rollback⟩ := body ran
  exact ⟨Raw.uniqueAt dec,root,called,rollback⟩

theorem shared (ok : execute k bs q = some (p,entry,early,r,no)) :
    ∃ s, GrantedAt k q p entry early r no.caller no.start s no.capture ∧
      Declined.check Raw.machine p q.budget (solo 0 no.start) s false 0 q.deniedFuel = some no :=
  (body (exposed.mp ok).2.2.2).2.1

theorem granted (ok : execute k bs q = some (p,entry,early,r,no)) :
    Granted k q p entry early r := by
  obtain ⟨s,grant,_⟩ := shared ok
  exact ⟨no.caller,no.start,s,no.capture,grant⟩

#print axioms exposed
#print axioms evaluated
#print axioms shared
#print axioms granted
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
