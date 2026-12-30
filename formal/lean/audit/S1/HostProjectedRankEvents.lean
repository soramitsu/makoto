import HostProjectedRankCarry

/-! Every successful data effect gives one of the priced successor
    events. At a non-test instruction the condition bit is irrelevant.
    Unsupported switch sites are excluded by the price checker. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

theorem plan (f : Func) {site : Nat} {sp : Schema.Span}
    (held : Holds m.host.calls.live.store hint)
    (ok : perform oracle p m op = .ok d) (known : (arms hint op).isSome = true) :
    ∃ b selected, d.advice = {condition := b} ∧
      (selected = true → arms hint op = some true) ∧
      Raw.plan p {condition := b} ⟨op,site,sp⟩ =
        Raw.plan p {condition := selected} ⟨op,site,sp⟩ := by
  have listed : Listed d op := (lawful obs oracle).lists p f m op d ok
  cases op
  case Switch => contradiction
  case If =>
    obtain ⟨b,adv,test⟩ := branch held ok
    exact ⟨b,b,adv,fun yes => congrArg some (test yes),rfl⟩
  all_goals
    simp only [Listed] at listed
    obtain ⟨b,adv⟩ := listed
    refine ⟨b,false,adv,by simp,?_⟩
    first | rfl | cases b <;> rfl

theorem events (held : Holds m.host.calls.live.store hint)
    (ok : effectAt machine (engine obs oracle) p root m c.live.stack = .ok d)
    (known : (choices hint c.live.stack).isSome = true) :
    Holds d.data.host.calls.live.store (carry p hint c.live.stack) ∧
    ∃ b, (b = true → choices hint c.live.stack = some true) ∧
      Raw.step machine p (allowance c) d.advice c = next p c b := by
  cases top : c.live.stack with
  | nil => rw [top] at ok; contradiction
  | cons h tail =>
    rw [top] at known ok
    cases h with
    | loop l phase first =>
      cases phase with
      | head =>
        obtain ⟨b,adv,test⟩ := loopTest (oracle := oracle) held (o := l.cond) ok
        exact ⟨(fun i eq => nomatch eq),b,fun yes => congrArg some (test yes),by rw [adv]; rfl⟩
      | top | body => cases ok; exact ⟨held,false,by simp,rfl⟩
    | block w =>
      cases found : machine.fetch w with
      | none =>
        rw [effectAt,found] at ok
        cases ok
        exact ⟨by simpa [carry,found] using held,false,by simp,rfl⟩
      | some pair =>
        obtain ⟨⟨op,i,sp⟩,y⟩ := pair
        rw [effectAt,found] at ok
        change perform oracle p m op = .ok d at ok
        simp only [choices,found] at known ⊢
        obtain ⟨b,choice,adv,used,same⟩ := plan root (site := i) (sp := sp) held ok known
        refine ⟨?_,choice,used,?_⟩
        · simp only [carry,found]
          exact applied held ok
        simp only [adv,next,Raw.step,top,dispatch,found,Raw.fetch,Bool.and_false,
          Bool.false_eq_true,if_false,same]

#print axioms plan
#print axioms events
end Makoto.S1.HostReserve.Projected.Controls
