import StatsConsumerRead

/-! The ordinary block generator resumes after the verified read. It
    receives the literal projection or record, and cannot refer to a
    moved slot or assume any extra facts about the refinement. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Consumer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Tag where
  index : Nat
  callSite : Nat
  bindSite : Nat
  readSite : Nat
  operation : Read
  keys : Composed.Labels
  deriving DecidableEq

def tag (h : Prefix) (v : Viewpoint) : Tag :=
  ⟨h.index,h.callSite,h.bindSite,v.site,v.read,Composed.labels h.build⟩

def versions (v : Viewpoint) := 1 :: 1 :: 1 :: List.replicate v.remaining 0

def generate (p : Program) (f : Func) : Option (Tag × List Obligation) := do
  let h ← inspect p f
  let v ← viewpoint h
  guard (StatsConstructor.verdict p h.target = some true)
  let first ← contract p f
  let o ← block p f [] v.rest 0 (versions v) (state h v)
  guard (o.next.isNone && o.exits.isEmpty)
  let duties := first ++ o.goals
  guard (duties.all (·.closed p))
  return (tag h v,duties.mergeSort Obligation.before)

variable [Meaning] {p : Program} {f : Func} {g : Tag} {gs : List Obligation}

/-- Prove a body rule over all budgets and interpretations. The suffix
    can include ordinary calls and uses their original recursion checks. -/
theorem sound (made : generate p f = some (g,gs)) (valid : ∀ t ∈ gs, t.Valid p) :
    Composed.BodyRule p f := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨h,ok,v,known,_,verdict,first,_,o,gen,_,ended,_,closed,rfl,rfl⟩ := made
  have ck := checked ok
  have good : StatsConstructor.AllValid p h.build.questions :=
    (StatsConstructor.verdict_iff (by simp [StatsConstructor.goals,ck.read])).mp verdict
  intro Q L code args body finite suits _ post falls within _ n
  have count := suits.count
  have empty : args = [] := by simpa [ck.params] using count
  subst args
  refine readStep L ok known good body within ?_ n
  intro w tail may u model n'
  have proofs : Sound p L.tot o.goals := by
    intro t inside _
    have mem : t ∈ first ++ o.goals := List.mem_append_right _ inside
    exact Obligation.good (List.all_eq_true.mp closed t mem)
      (valid t ((List.mergeSort_perm _ _).mem_iff.mpr mem))
  have base : Base p [] (inputs []) 0 (seed p []) 0 :=
    ⟨Nat.le_refl _,by intro ρ _ l a at'; simp at at'⟩
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at ended
  refine every finite post falls v.rest may 0 (versions v) (state h v) o 0 (seed p []) gen proofs
    base w tail n' u [] ⟨_,.refl,model⟩ (fun m _ => ⟨?_,?_⟩)
  · intro σ at'; rw [ended.1] at at'; contradiction
  · intro x inside; rw [ended.2] at inside; contradiction

end Makoto.S1.Raw.Full.Goal.Package.Consumer
