import WindowsPrefixCertificate
import WindowsPrefixBound

/-! Successful translation bounds the number of input observations,
    independently of the parameter types and contents. No read count
    supplied by the producer is trusted. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan Tuple)
open Invocation (Request Report translate)

def limitFor (q : Request) : Nat :=
  max (q.sizes.workerFuel + q.sizes.afterFuel) q.deniedFuel

variable {bs : List UInt8} {q : Request} {k : Plan} {args : Tuple} {a : Report}
    {width : Nat} {i : Calls.Oracle}

theorem sufficient (ok : Domain.row k q args = some a) (large : limitFor q ≤ width) :
    within k q width args a = true := by
  simp only [Domain.row,Invocation.assemble,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,_,_,_,ran,_,_,_,_,_,_,_,_,rfl⟩ := ok
  obtain ⟨n,used,le⟩ := readBound ran
  simp only [within,Option.any_eq_true,decide_eq_true_eq]
  exact ⟨n,used,Nat.le_trans le large⟩

theorem changeStream (ready : Domain.Ready bs q.depth k)
    (ok : translate bs {q with args := args} = some a)
    (goals : Invocation.AllGoals a) (same : Agree (limitFor q) q.input i) :
    ∃ u, translate bs {{q with input := i} with args := args} = some u ∧
      u.grant = a.grant ∧ u.refusal = a.refusal ∧
      Invocation.Correct bs {{q with input := i} with args := args} u := by
  rw [← Domain.readyRow ready] at ok
  obtain ⟨u,replayed,grant,refusal,pass⟩ := rowInput ok (sufficient ok (Nat.le_refl _)) same
  have original := (Invocation.validity ((Domain.readyRow ready args).symm.trans ok)).mpr goals
  rw [Domain.readyRow (q := {q with input := i}) ready] at replayed
  exact ⟨u,replayed,grant,refusal,Invocation.sound replayed
    ((Invocation.validity replayed).mp (pass.trans original))⟩

#print axioms sufficient
#print axioms changeStream
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
