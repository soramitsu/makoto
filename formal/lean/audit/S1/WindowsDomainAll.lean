import WindowsDomainPlan

/-! Every tuple comes from the decoded parameter declarations. A
    missing report counts as failure, including exhausted budgets,
    a rejected instruction and an incomplete scheduler exploration. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation

def checkOne (k : Plan) (q : Request) (xs : Tuple) : Bool :=
  (row k q xs).any (Invocation.accepts {q with args := xs})

def check (bs : List UInt8) (q : Request) (limit : Nat) : Option Plan := do
  let k ← prepare bs q.depth limit
  guard (k.inputs.all (checkOne k q))
  return k

def At (bs : List UInt8) (q : Request) (xs : Tuple) :=
  let u := {q with args := xs}
  ∃ a, translate bs u = some a ∧ Invocation.Correct bs u a

def Every (bs : List UInt8) (q : Request) (k : Plan) :=
  ∀ xs, Static.Admissible k.core k.fn xs → Goal.Within k.core k.fn xs → At bs q xs

variable {bs : List UInt8} {q : Request} {limit : Nat} {k : Plan} {xs : Tuple}

theorem oneIff (ok : prepare bs q.depth limit = some k) :
    checkOne k q xs = true ↔ At bs q xs := by
  rw [checkOne,sameRow ok]
  unfold At
  dsimp only
  cases made : translate bs {q with args := xs} with
  | none => simp
  | some a => simp [Invocation.validity made,Invocation.equivalent made]

theorem everyIff (ok : prepare bs q.depth limit = some k) :
    k.inputs.all (checkOne k q) = true ↔ Every bs q k := by
  have iff := (inputsExact ok).2.2.2
  rw [List.all_eq_true]
  constructor
  · intro all args admit within
    exact (oneIff ok).mp (all args ((iff args).mpr ⟨admit,within⟩))
  intro all args mem
  obtain ⟨admit,within⟩ := (iff args).mp mem
  exact (oneIff ok).mpr (all args admit within)

theorem checked : check bs q limit = some k ↔
    prepare bs q.depth limit = some k ∧ Every bs q k := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨k,built,_,all,rfl⟩
    exact ⟨built,(everyIff built).mp all⟩
  rintro ⟨built,every⟩
  exact ⟨k,built,(),(everyIff built).mpr every,rfl⟩

theorem counterexample (ok : prepare bs q.depth limit = some k) :
    check bs q limit = none ↔
      ∃ xs ∈ k.inputs, Static.Admissible k.core k.fn xs ∧ Goal.Within k.core k.fn xs ∧
        ¬ At bs q xs := by
  have iff := (inputsExact ok).2.2.2
  cases v : k.inputs.all (checkOne k q) with
  | true =>
    have hit := checked.mpr ⟨ok,(everyIff ok).mp v⟩
    rw [hit]
    exact ⟨nofun,fun ⟨x,_,h,g,miss⟩ => False.elim (miss ((everyIff ok).mp v x h g))⟩
  | false =>
    have no : ¬ Every bs q k := fun all => Bool.noConfusion (v.symm.trans ((everyIff ok).mpr all))
    unfold Every at no
    simp only [Classical.not_forall] at no
    obtain ⟨xs,h,g,miss⟩ := no
    exact ⟨fun _ => ⟨xs,(iff xs).mpr ⟨h,g⟩,h,g,miss⟩,
      fun _ => by simp [check,ok,-List.all_eq_true,v,guard]⟩

#print axioms oneIff
#print axioms everyIff
#print axioms checked
#print axioms counterexample
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
