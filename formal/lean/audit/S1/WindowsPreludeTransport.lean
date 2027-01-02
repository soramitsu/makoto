import WindowsPreludeEntryInput
import WindowsPreludeVerify

/-! The ordinary prefix may call functions and read bytes. Matching
    input through the read bound preserves the prefix tape, both
    return sites, all generated rows and the scheduler leaves. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Request Report)

variable {k : Nat} {bs : List UInt8} {q : Request} {early : Tape}
    {a : Report} {i : Calls.Oracle}

theorem transport (ok : translate k bs q = some (early,a))
    (same : Prefix.Agree (width q) q.input i) :
    ∃ u, translate k bs {q with input := i} = some (early,u) ∧
      u.core = a.core ∧ u.entry = a.entry ∧ u.table = a.table ∧
      u.grant = a.grant ∧ u.refusal = a.refusal ∧ u.leaves = a.leaves ∧
      Invocation.accepts {q with input := i} u = Invocation.accepts q a := by
  simp only [translate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
  obtain ⟨u,j,t,side,p,id,early,r,no,ran,gs,first,hs,second,zs,tree,_,all,rfl,rfl⟩ := ok
  obtain ⟨dec,root,scan,bodyAt⟩ := exposed.mp ran
  obtain ⟨v,a,c,d,h,l,g,hit⟩ := entryInput bodyAt same
  let next : JoinResults := ⟨Prefix.replace r.worker a h,Prefix.replace r.parent c l⟩
  let fallback := {no with
    before := {no.before with input := v}
    capture := Stdin.transferInput no.capture v
    out := Prefix.replace no.out d g}
  have again : execute k bs {q with input := i} = some (p,id,early,next,fallback) :=
    exposed.mpr ⟨dec,root,scan,hit⟩
  refine ⟨⟨p,id,t,next,fallback,gs,hs,zs⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [translate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq]
  exact ⟨u,j,t,side,p,id,early,next,fallback,again,gs,first,hs,second,zs,tree,(),all,rfl,rfl⟩

theorem sameEvidence (ok : translate k bs q = some (early,a))
    (goals : Invocation.AllGoals a) (same : Prefix.Agree (width q) q.input i) :
    ∃ u, verify k bs {q with input := i} a.grant a.refusal = some (early,u) ∧
      u.leaves = a.leaves := by
  obtain ⟨u,ran,_,_,_,first,second,leaves,pass⟩ := transport ok same
  have good := sound ran ((validity ran).mp (pass.trans ((validity ok).mpr goals)))
  exact ⟨u,verified.mpr ⟨ran,first.symm,second.symm,good⟩,leaves⟩

#print axioms transport
#print axioms sameEvidence
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
