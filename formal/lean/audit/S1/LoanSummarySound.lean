import LoanSummaryRules

/-! From independently checked summaries to total correctness of the
original sequence environment. The result names the actual S1 program,
including its calls, locals, run judgment and termination property. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open Sequence Lengths Lengths.Calls
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Result (spec : Spec) (d : Env) (i : Nat) (f : Proc) (s t : Frame) : Prop where
  final : Final d i f s t
  summary : spec i f s t
  termination : Terminates (Sequence.program d) ((Sequence.program d).lookup i).body (some s)
  execution : ∃ g, Run (Sequence.program d) ((Sequence.program d).lookup i).body (some s)
    (some t) (.ret .unit) g ∧ g
  safe : ∀ out flow g, Run (Sequence.program d) ((Sequence.program d).lookup i).body (some s)
    out flow g → g ∧ (flow = .cut ∨ out = some t ∧ flow = .ret .unit)
  unique : ∀ u, Final d i f s u → u = t

structure Guarantee (spec : Spec) (d : Env) : Prop where
  contracts : Accurate spec d
  goals : AllGoals (Sequence.program d)
  correct : Makoto.S1.Correct (Sequence.program d)
  returns : ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s →
    ∃ t, Result spec d i f s t

variable {spec : Spec} {d : Env} {i : Nat} {f : Proc} {s : Frame}
  {block : Block} {tickets : Oracle} {p : Schema.Program}
  {table : TableAt} {σ : Scope} {result : Frame → Prop}
  {initial : Frame} {post : Post (Option Frame) Value}

theorem blockWP (contracts : Accurate spec d)
    (typed : Valid d.types f.slots s)
    (static : sites d.types f table σ block = true)
    (checked : obligations spec d i f table result block s)
    (complete : ∀ t, Valid d.types f.slots t → Returns f.formals s t →
      Steps d i f block s t → post (some t) (.ret .unit)) :
    wp (Sequence.program d) (i,some initial) (generate i block) post (some s) := by
  induction block generalizing σ s with
  | done ops =>
    obtain ⟨_,seen,_⟩ := checked
    obtain ⟨actual,v,k⟩ := scanned typed (scannedAll typed static seen) i
    exact wpLocals actual (complete _ v k.returns (.done actual))
  | call ops site plan rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp static
    obtain ⟨_,_,seen,target,allowed,continueWith⟩ := checked
    obtain ⟨actual,v,k⟩ := scanned typed (scannedAll typed head seen) i
    obtain ⟨small,bindings,protect,forms,entry⟩ := prepared v allowed
    rw [generate]
    apply wpLocals actual
    apply Sequence.wpCall target small bindings.bindings.1 entry
    intro out final
    obtain ⟨u,after,preserved,reply⟩ :=
      respond bindings v protect final.typed (final.returns.reindex forms)
    have summary := contracts _ _ target _ entry _ final
    refine ⟨u,reply.orders _ (.refl _),ih after tail (continueWith out u summary reply) ?_⟩
    intro t valid kept walked
    exact complete t valid ((k.returns.trans preserved).trans kept)
      (.call actual target small bindings entry final.steps reply walked)

theorem goals (certified : Certified p d tickets) (closed : Closed spec d tickets) :
    AllGoals (Sequence.program d) := by
  have contracts := accurate certified closed
  intro i state pre
  cases target : d.lookup i with
  | none => simp [Sequence.program,target,missing] at pre
  | some f =>
    rw [Sequence.link target] at pre ⊢
    obtain ⟨s,rfl,start⟩ := pre
    obtain ⟨_,_,checked⟩ := certified i f target
    apply blockWP contracts start.valid checked (closed i f target s start)
    exact fun t valid kept steps => ⟨s,t,rfl,rfl,rfl,valid,kept,steps⟩

theorem sound (certified : Certified p d tickets) (closed : Closed spec d tickets) :
    Guarantee spec d := by
  have contracts := accurate certified closed
  have all := goals certified closed
  have correct := Makoto.S1.sound all
  refine ⟨contracts,all,correct,?_⟩
  intro i f lookup s init
  have pre : ((Sequence.program d).lookup i).pre (some s) := by
    rw [Sequence.link lookup]
    exact ⟨_,rfl,init⟩
  obtain ⟨term,_,_,safe,run,h,post⟩ :=
    correct.total i (some s) pre (by rw [Sequence.link lookup]; rfl)
  rw [Sequence.link lookup] at post
  obtain ⟨_,t,eq,rfl,rfl,final⟩ := post
  cases eq
  refine ⟨t,final,contracts _ _ lookup _ init _ final,term,⟨_,run,h⟩,?_,
    fun u other => deterministic other.steps final.steps⟩
  intro u flow g reached
  obtain ⟨guarded,cut|⟨w,rfl,returned⟩⟩ := correct.safe i (some s) pre u flow g reached
  · exact ⟨guarded,.inl cut⟩
  rw [Sequence.link lookup] at returned
  obtain ⟨_,_,equal,rfl,rfl,other⟩ := returned
  cases equal
  exact ⟨guarded,.inr ⟨congrArg some (deterministic other.steps final.steps),rfl⟩⟩

theorem refuse (certified : Certified p d tickets)
    (lookup : d.lookup i = some f) (init : Starts d.toWorld f s)
    (impossible : ∀ t, Final d i f s t → ¬ spec i f s t) :
    ¬ Closed spec d tickets := by
  intro accepted
  obtain ⟨t,r⟩ := (sound certified accepted).returns i f lookup s init
  exact impossible t r.final r.summary

end Makoto.S1.Loans.Nested.Borrow.Summary
