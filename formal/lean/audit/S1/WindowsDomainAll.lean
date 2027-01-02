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
  ∀ (m : Goal.Meaning) xs, Static.Admissible k.core k.fn xs →
    @Goal.Requires m k.core k.fn xs → At bs q xs

variable {bs : List UInt8} {q : Request} {limit : Nat} {k : Plan} {xs : Tuple}

theorem oneIff (ok : prepare bs q.depth limit = some k) :
    checkOne k q xs = true ↔ At bs q xs := by
  rw [checkOne,sameRow ok]
  unfold At
  dsimp only
  cases made : translate bs {q with args := xs} with
  | none => simp
  | some a => simp [Invocation.validity made,Invocation.equivalent made]

theorem hasModel (ok : prepare bs q.depth limit = some k) : ∃ m, Goal.Follows k.core m :=
  (ordinaryChecked (prepared ok).1).2.2.2.1

theorem everyIff (ok : prepare bs q.depth limit = some k) :
    k.inputs.all (checkOne k q) = true ↔ Every bs q k := by
  have iff := (inputsExact ok).2.2.2
  rw [List.all_eq_true]
  constructor
  · intro all m args admit req
    exact (oneIff ok).mp (all args ((iff m args).mpr ⟨admit,req⟩))
  intro all args mem
  obtain ⟨m,_⟩ := hasModel ok
  obtain ⟨admit,req⟩ := (iff m args).mp mem
  exact (oneIff ok).mpr (all m args admit req)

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
      ∃ xs ∈ k.inputs, Static.Admissible k.core k.fn xs ∧
        (∀ m, @Goal.Requires m k.core k.fn xs) ∧ ¬ At bs q xs := by
  have iff := (inputsExact ok).2.2.2
  cases v : k.inputs.all (checkOne k q) with
  | true =>
    obtain ⟨m,_⟩ := hasModel ok
    have hit := checked.mpr ⟨ok,(everyIff ok).mp v⟩
    rw [hit]
    exact ⟨nofun,fun ⟨x,_,h,g,miss⟩ => False.elim (miss ((everyIff ok).mp v m x h (g m)))⟩
  | false =>
    have no : ¬ Every bs q k := fun all => Bool.noConfusion (v.symm.trans ((everyIff ok).mpr all))
    unfold Every at no
    simp only [Classical.not_forall] at no
    obtain ⟨m,xs,h,g,miss⟩ := no
    have mem := (iff m xs).mpr ⟨h,g⟩
    exact ⟨fun _ => ⟨xs,mem,h,fun r => ((iff r xs).mp mem).2,miss⟩,
      fun _ => by simp [check,ok,-List.all_eq_true,v,guard]⟩

#print axioms hasModel
#print axioms oneIff
#print axioms everyIff
#print axioms checked
#print axioms counterexample
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
