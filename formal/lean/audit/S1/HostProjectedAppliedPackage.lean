import HostProjectedAppliedRun

/-! Postconditions with applications for ordinary Windows pairs.
    Recover the generated rows, the original guards and equations,
    and the postcondition checks at every possible returned host state. -/
namespace Makoto.S1.HostReserve.Projected.Applied
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : WindowsContracts.Route}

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
    (∃ d t ls, QuestionText.pair bytes observer (.ordinary r) = some (d,p,t,ls) ∧
      (∀ doc, QuestionText.Represents observer doc ↔ doc = d) ∧ Duty.Position p f d ls gs) ∧
    (∃ m, Goal.Follows p m) ∧
    ∀ m, Goal.Follows p m → @Duty.Valid m p gs ∧ @Runs m bytes p i f := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨d,p',t,ls,pair,f',idx,_,⟨ret,plain⟩,gs',pass,q,table,roots,sameP,sameF,sameG⟩ := ok
  subst p' f' gs'
  obtain ⟨unique,source⟩ := QuestionText.certified pair
  obtain ⟨body,made,pos⟩ := positioned pair idx pass
  have dec := source.decoded
  have same : q = p := Option.some.inj ((decoded roots).1.symm.trans dec)
  subst q
  have evidence : Evidence bytes p f gs := ⟨made,ret,plain,table,roots⟩
  refine ⟨dec,source.canonical,idx,body,declaration made,⟨d,t,ls,pair,unique,pos⟩,source.model,?_⟩
  obtain ⟨code,has⟩ := Option.isSome_iff_exists.mp body
  intro m follows
  letI := m
  have all := source.every m follows
  have proofs := Duty.justified pos all.2.1
  have model := (QuestionText.closed (QuestionText.paired.mp pair).2).every m follows
  have direct := Typed.Mixed.direct Typed.realizes dec model.calls
  refine ⟨proofs,?_⟩
  intro next args good pre input
  obtain ⟨budget,enough⟩ := direct next _ _ code idx has args good pre input
  constructor
  · intro b obs w fuel oracle tape
    rcases budget b obs w fuel oracle tape with done|limit
    · exact .inl (delivered follows evidence proofs idx has good pre done)
    exact .inr limit.2
  intro total
  obtain ⟨depth,steps,finish⟩ := enough total
  refine ⟨depth,steps,?_⟩
  intro b deep long obs w fuel room oracle tape
  rcases finish b deep long obs w fuel room oracle tape with done|⟨bad,_⟩
  · exact delivered follows evidence proofs idx has good pre done
  contradiction

#print axioms package
end Makoto.S1.HostReserve.Projected.Applied
