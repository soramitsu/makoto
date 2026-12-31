import HostProjectedFieldsRun

/-! The paired release supplies every generated body obligation
    and both outcomes of the allocating interpreter for every selected
    function. The parent route is restricted to ordinary Echo slots. -/
namespace Makoto.S1.HostReserve.Projected.Fields
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {selected : List Nat}
open Goal.WindowsMeaning

open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
open Cooperative.Network

def Runs [m : Goal.Meaning] (bytes : List UInt8) (p : Schema.Program) (i : Nat) (f : Func) :=
  ∀ next args, Static.Admissible p f args → Refinements.Precondition m p f args →
    Proper p (Specifications.Bounds.before args) f.requires ∧ ∀ input,
    (∀ (b : Raw.Budget) (obs : HostLive.Machine.Obs) w fuel oracle tape,
      let a := actual (obs := obs) ⟨i,args,b,fuel,next,w,input⟩ oracle tape
      Answered bytes p f a ∨ Typed.Mixed.Refused bytes p a) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
      depth ≤ b.depth → steps ≤ b.steps →
        ∀ (obs : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle tape, Answered bytes p f
            (actual (obs := obs) ⟨i,args,b,fuel,next,w,input⟩ oracle tape))

theorem package (ok : verify bytes observer r selected = some p) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    (∃ m, Goal.Follows p m) ∧
    ∃ d packet ls, QuestionText.pair bytes observer r = some (d,p,packet,ls) ∧
      (∀ doc, QuestionText.Represents observer doc ↔ doc = d) ∧
      ∀ i ∈ selected, ∃ f rows, p.fns[i]? = some f ∧ f.body.isSome = true ∧
        EchoProgram.picked p f = some rows ∧
        Duty.Position p f d ls (Discharged.publicBody (i,rows)) ∧
        ∀ m, Goal.Follows p m →
          @Duty.Valid m p (Discharged.publicBody (i,rows)) ∧ @Runs m bytes p i f := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨d,_,packet,ls,pair,_,⟨⟨_,sizes⟩,each⟩,rfl⟩ := ok
  obtain ⟨unique,source⟩ := QuestionText.certified pair
  refine ⟨source.decoded,source.canonical,source.model,d,packet,ls,pair,unique,?_⟩
  intro i mem
  have picked := List.all_eq_true.mp each i mem
  simp only [accepts,Bool.and_eq_true,Option.any_eq_true] at picked
  obtain ⟨allowed,f,idx,⟨⟨body,ret⟩,typed⟩,viewed⟩ := picked
  obtain ⟨rows,made,pos⟩ := positioned pair idx body
  refine ⟨f,rows,idx,body,made,pos,?_⟩
  obtain ⟨code,has⟩ := Option.isSome_iff_exists.mp body
  intro m follows
  letI := m
  have all := source.every m follows
  refine ⟨Duty.justified pos all.2.1,?_⟩
  intro next args good pre
  refine ⟨atEntry viewed typed idx good pre,?_⟩
  intro input
  obtain ⟨budget,enough⟩ := slot pair allowed follows next _ _ idx has args good
    (Refinements.pre pre) input
  constructor
  · intro b obs w fuel oracle tape
    by_cases depth : b.depth = 0
    · exact .inr (Typed.Mixed.zero source.decoded depth)
    rcases Typed.Mixed.directCase Typed.realizes source.decoded idx
        ((budget b (Nat.pos_of_ne_zero depth) obs w).1 fuel) oracle tape with done|limit
    · exact .inl (delivered viewed typed ret sizes idx has good done)
    exact .inr limit.2
  intro total
  obtain ⟨depth,steps,finish⟩ := enough total
  refine ⟨depth+1,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  rcases Typed.Mixed.directCase Typed.realizes source.decoded idx
      ((finish b (by omega) (by omega) long obs w).2 rfl fuel room) oracle tape with done|⟨bad,_⟩
  · exact delivered viewed typed ret sizes idx has good done
  contradiction

#print axioms package
end Makoto.S1.HostReserve.Projected.Fields
