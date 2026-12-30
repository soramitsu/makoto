import HostProjectedOptionRun

/-! Selected results on ordinary releases and ordinary Echo slots.
    Recover the generated rows, the original guards and equations,
    and the postcondition checks at every possible returned host state. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}

open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
open Cooperative.Network

def Runs [Goal.Meaning] (bytes : List UInt8) (p : Schema.Program) (i : Nat) (f : Func) :=
  ∀ next args, Static.Admissible p f args → Goal.Requires p f args → ∀ input,
    (∀ (b : Raw.Budget) (obs : HostLive.Machine.Obs) w fuel oracle tape,
      let a := actual (obs := obs) ⟨i,args,b,fuel,next,w,input⟩ oracle tape
      Answered bytes p f a ∨ Typed.Mixed.Refused bytes p a) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
      depth ≤ b.depth → steps ≤ b.steps →
        ∀ (obs : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle tape, Answered bytes p f
            (actual (obs := obs) ⟨i,args,b,fuel,next,w,input⟩ oracle tape))

theorem package (ok : verify bytes observer r i = some (p,f,gs)) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.fns[i]? = some f ∧ f.body.isSome = true ∧ Goal.contract p f = some gs ∧
    (∃ d t ls, QuestionText.pair bytes observer r = some (d,p,t,ls) ∧
      (∀ doc, QuestionText.Represents observer doc ↔ doc = d) ∧ Duty.Position p f d ls gs) ∧
    (∃ m, Goal.Follows p m) ∧
    ∀ m, Goal.Follows p m → @Duty.Valid m p gs ∧ @Runs m bytes p i f := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨d,p',t,ls,pair,f',idx,_,⟨⟨permitted,ret⟩,plain⟩,gs',pass,q,table,roots,sameP,sameF,sameG⟩ := ok
  subst p' f' gs'
  obtain ⟨unique,source⟩ := QuestionText.certified pair
  obtain ⟨body,made,pos⟩ := positioned pair idx pass
  have dec := source.decoded
  have same : q = p := Option.some.inj ((decoded roots).1.symm.trans dec)
  subst q
  have evidence : Evidence bytes p f gs := ⟨made,ret,plain,_,table,roots⟩
  refine ⟨dec,source.canonical,idx,body,declaration made,⟨d,t,ls,pair,unique,pos⟩,source.model,?_⟩
  obtain ⟨code,has⟩ := Option.isSome_iff_exists.mp body
  intro m follows
  letI := m
  have all := source.every m follows
  have proofs := Duty.justified pos all.2.1
  have direct : ∀ next, HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p next i := by
    cases r with
    | ordinary _ =>
      have model := (QuestionText.closed (QuestionText.paired.mp pair).2).every m follows
      exact fun next => model.calls next i
    | parent =>
      have boundary := (QuestionText.echo (QuestionText.paired.mp pair).2).1 m follows
      exact fun next => (boundary.executed next i (of_decide_eq_true permitted)).2
  refine ⟨proofs,?_⟩
  intro next args good pre input
  obtain ⟨budget,enough⟩ := direct next _ _ idx has args good pre input
  constructor
  · intro b obs w fuel oracle tape
    by_cases depth : b.depth = 0
    · exact .inr (Typed.Mixed.zero dec depth)
    rcases Typed.Mixed.directCase Typed.realizes dec idx
        ((budget b (Nat.pos_of_ne_zero depth) obs w).1 fuel) oracle tape with done|limit
    · exact .inl (delivered follows evidence proofs idx has good pre done)
    exact .inr limit.2
  intro total
  obtain ⟨depth,steps,finish⟩ := enough total
  refine ⟨depth+1,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  rcases Typed.Mixed.directCase Typed.realizes dec idx
      ((finish b (by omega) (by omega) long obs w).2 rfl fuel room) oracle tape with done|⟨bad,_⟩
  · exact delivered follows evidence proofs idx has good pre done
  contradiction

#print axioms package
end Makoto.S1.HostReserve.Projected.OptionCases
