import HostLoanReply
import HostPendingHead

/-! A direct local call from the host walk. Derive the actual precondition
    and resume the caller using the callee's postcondition and delivered
    result. The loan here is a single shared byte range. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {dst i l a b site : Nat}
  {sp : Schema.Span} {args : List Full.Value} {tail : Block} {s : Store}
  {R : Store → Prop} {data : Full.Value}

theorem ordinaryReply {actuals : List Arg} {entry : List (Option Term)}
    {n : Nat} {vers : List Nat} {σ : Sym} {o : Goal.Out}
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (step : HostQuestions.stmt p f entry none
      ⟨.Call (some dst) (.Fn i) actuals [],site,sp⟩ n vers σ = some o) :
    σ.low n = true ∧ g.body.isSome = true ∧
      ∃ ts, HostQuestions.inputs p f σ g 0 g.params actuals = some ts ∧
        replyUsing p f entry (some ts) site n vers σ (some dst) g actuals [] = some o := by
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  rename_i old
  simp only [HostQuestions.action,HostQuestions.dispatch,HostQuestions.direct,atSlot,
    ordinary,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Static.guarded] at step
  obtain ⟨_,_,_,body,reply⟩ := step
  refine ⟨old,body,?_⟩
  cases inp : HostQuestions.inputs p f σ g 0 g.params actuals with
  | some ts => rw [inp] at reply; exact ⟨ts,rfl,reply⟩
  | none => simp [inp,replyUsing] at reply

theorem rangeCall [Meaning]
    (left : Pending p f args
      (⟨.Call (some dst) (.Fn i) [.Shared ⟨l,[.Range a b]⟩] [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = [⟨0,.Ref⟩])
    (read : Full.view s ⟨l,[.Range a b]⟩ true = some data) :
    Goal.Requires p g [data] ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Promises p g [data] r v → Goal.Delivered [] s r (some dst) v u →
      Full.typed p f u = true → Pending p f args tail u R := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,step,good,model,_,done⟩ := left.headStep
  obtain ⟨old,_,ts,ins,reply⟩ := ordinaryReply atSlot ordinary step
  simp only [params,HostQuestions.inputs,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ins
  obtain ⟨t,passed,rfl⟩ := ins
  obtain ⟨value,low,short⟩ := HostQuestions.rangeInput model.sim old passed read
  have ro : ∀ j, exclusive g j = false := by
    intro j
    cases j <;> simp [exclusive,params]
  have within : Within p g [data] := by
    rintro (_|j) v d ty present decl eq
    · simp at present
      subst v
      exact short _ _ decl eq
    · simp at present
  have shown : ∀ (j : Nat) (x : Term) (v : Full.Value), [t][j]? = some x →
      [data][j]? = some v → x.val p ρ = image v ∧ x.low n = true := by
    rintro (_|j) x v atTerm atVal
    · simp at atTerm atVal
      subst x v
      exact ⟨value,low⟩
    · simp at atTerm
  obtain ⟨pre,post⟩ := HostQuestions.loanReply model old reply good ro rfl rfl within rfl shown
  refine ⟨pre,?_⟩
  intro v r u fit promises delivered shape
  obtain ⟨τ,ρ',next,same,after⟩ := post v r u fit promises delivered shape
  exact done τ next u ρ' same after

#print axioms rangeCall
end Makoto.S1.HostLive.StaticFlow.Wrapper
