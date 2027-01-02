import WindowsPausesTypedBody

/-! Read and check the original program before running both branches
    of the same spawn. The fallback starts at the entry and reaches the
    refusal arm without executing any of the successful arm's yields. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def execute (k : Nat) (bs : List UInt8) (q : Invocation.Request) :
    Option (Schema.Program × Nat × JoinResults × Invocation.Denial) := do
  let p ← Raw.decodeAll bs
  let entry ← p.entry
  guard (Registry.checks p q.depth && Registry.defined p entry)
  Invocation.continuations q.budget q.args q.input q.deniedFuel
    (atCount k p entry q.budget q.args q.input q.sizes)

variable {bs : List UInt8} {k fid entry : Nat} {q : Invocation.Request} {p u : Schema.Program}
    {r : JoinResults} {no : Invocation.Denial}

theorem branches (ok : Invocation.continuations q.budget q.args q.input q.deniedFuel
    (atCount k p entry q.budget q.args q.input q.sizes) = some (u,fid,r,no)) :
    p = u ∧ entry = fid ∧ Granted k q p entry r ∧ p.fns[entry]? = some no.caller ∧
    ∀ seed code, Recovery p entry q.budget seed code [] 0 no := by
  simp only [Invocation.continuations,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨u,i,g,r,ran,f,fn,cfg,init,store,_,no,bad,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨rfl,rfl,_,grant⟩ := body (q := q) ran
  obtain ⟨current,path,_⟩ := Declined.verified bad
  change p.fns[entry]? = some no.caller at current
  cases Option.some.inj (fn.symm.trans current)
  have site : cfg = no.start := Option.some.inj path.atFork
  subst cfg
  exact ⟨rfl,rfl,grant,current,fun seed code =>
    recovery (code := code) (early := []) (Typed.start seed init) bad⟩

theorem exposed :
    execute k bs q = some (p,entry,r,no) ↔
    Raw.decodeAll bs = some p ∧ p.entry = some entry ∧
    (Registry.checks p q.depth && Registry.defined p entry) = true ∧
    Invocation.continuations q.budget q.args q.input q.deniedFuel
      (atCount k p entry q.budget q.args q.input q.sizes) = some (p,entry,r,no) := by
  simp only [execute,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded]
  constructor
  · rintro ⟨u,dec,j,root,_,ready,run⟩
    obtain ⟨rfl,rfl,_⟩ := branches (q := q) run
    exact ⟨dec,root,ready,run⟩
  · rintro ⟨dec,root,ready,run⟩
    exact ⟨p,dec,entry,root,(),ready,run⟩

theorem evaluated (ok : execute k bs q = some (p,entry,r,no)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ p.entry = some entry ∧
    p.fns[entry]? = some no.caller ∧
    ∀ seed code, Recovery p entry q.budget seed code [] 0 no := by
  obtain ⟨dec,root,_,run⟩ := exposed.mp ok
  exact ⟨Raw.uniqueAt dec,root,(branches (q := q) run).2.2.2⟩

theorem granted (ok : execute k bs q = some (p,entry,r,no)) : Granted k q p entry r :=
  (branches (q := q) (exposed.mp ok).2.2.2).2.2.1

#print axioms branches
#print axioms exposed
#print axioms evaluated
#print axioms granted
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
