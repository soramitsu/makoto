import IntegratedDispatch

/- Sufficient local obligations for a concrete implementation to invoke the
   normalized step theorem. Neither a concrete-call footprint nor local
   simulation is inferred from equality of assembled operation tables. -/
namespace NiuePay.IntegratedBridge
open InnerHandlers InnerPaths InnerCleanup EffectExecution IntegratedMachine
open IntegratedDispatch
set_option autoImplicit false
set_option maxRecDepth 16384

variable {α β A B S T X : Type} {r : Runtime α β}

inductive Path (edge : X → X → Prop) : X → X → Prop where
  | stop (x : X) : Path edge x x
  | more {x y z : X} : edge x y → Path edge y z → Path edge x z

/-- All concrete executions start at the supplied call arguments. A single
    concrete transition may perform several translated steps or just change
    private storage. Only reachable related configurations need a proof. -/
structure Link (v : View r A B S T) (name : String) (p : EffectProgram.Pair)
    (args : List Scalar.Arg) (input : Store (World α)) (X : Type) where
  edge : X → X → Prop
  enter : β → X
  leave : X → β → Prop
  relates : X → Config T → Prop
  execution : ∀ pre post, r.state pre = input → r.flag pre = false → r.call name args pre post →
    ∃ last, Path edge (enter pre) last ∧ leave last post
  start : ∀ pre, r.state pre = input → r.flag pre = false →
    relates (enter pre) ([.execute p.c],.normal,v.load args pre)
  progress : ∀ x y q, edge x y → relates x q →
    ∃ u, Steps v.implementation q u ∧ relates y u
  stop : ∀ x q post, relates x q → leave x post →
    ∃ final, q = ([],final) ∧ v.decode final = some (result r post)

variable {v : View r A B S T} {name : String} {p : EffectProgram.Pair}
  {args : List Scalar.Arg} {input : Store (World α)}
  (l : Link v name p args input X)

theorem prefixSteps {x y : X} (prefixPath : Path l.edge x y)
    (q : Config T) (ok : l.relates x q) :
    ∃ u, Steps v.implementation q u ∧ l.relates y u := by
  induction prefixPath generalizing q with
  | stop => exact ⟨q,.refl _,ok⟩
  | more edge _ ih =>
    obtain ⟨u,steps,near⟩ := l.progress _ _ _ edge ok
    obtain ⟨z,rest,far⟩ := ih _ near
    exact ⟨z,transitive steps rest,far⟩

theorem forward {q u : Config T} (h : Steps v.implementation q u) :
    Steps v.sail (IntegratedMachine.observe v.state q) (IntegratedMachine.observe v.state u) := by
  induction h with
  | refl => exact .refl _
  | take _ ih =>
    apply Steps.take
    rwa [← simulate v.models]

theorem prefixSimulation (mem : (name,p) ∈ EffectProgram.batches.flatten)
    (pre : β) (state : r.state pre = input) (clear : r.flag pre = false)
    (y : X) (prefixPath : Path l.edge (l.enter pre) y) :
    ∃ u, l.relates y u ∧ Steps v.sail ([.execute p.sail],.normal,v.initial args input)
        (IntegratedMachine.observe v.state u) := by
  obtain ⟨u,steps,h⟩ := prefixSteps l prefixPath _ (l.start pre state clear)
  have path := forward (v:=v) steps
  simp only [IntegratedMachine.observe,EffectProgram.project,v.loaded args pre clear,state] at path
  have same : p.c = p.sail := List.map_inj_left.mp EffectProgram.complete _ mem
  rw [same] at path
  exact ⟨u,h,path⟩

include l in
theorem matchesCall : Matches v name p args input := by
  intro pre post state clear call
  obtain ⟨last,path,leave⟩ := l.execution _ _ state clear call
  obtain ⟨u,steps,related⟩ := prefixSteps l path _ (l.start pre state clear)
  obtain ⟨final,rfl,decoded⟩ := l.stop _ _ _ related leave
  exact ⟨final,steps,decoded⟩

include l in
theorem realized : EffectLookup.Realizes v name p args input :=
  realizes v name p args input (matchesCall l)

#print axioms prefixSteps
#print axioms forward
#print axioms prefixSimulation
#print axioms matchesCall
#print axioms realized
end NiuePay.IntegratedBridge
