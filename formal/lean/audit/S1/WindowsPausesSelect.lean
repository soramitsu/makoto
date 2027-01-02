import WindowsPausesReplay

/-! Recover a unique certificate row for a concrete stream. Replaying
    its two return lists against that stream checks both executions,
    including the unread suffix in the caller and worker states. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Word oracle Agree)
open Domain (Plan Tuple)
open Invocation (Request Report)

variable {k limit cap : Nat} {d : Plan} {q : Request} {args : Tuple}
    {t : Transcript} {ts : List Transcript} {bs : List UInt8}

theorem replayAt (ready : Domain.Ready bs q.depth d)
    (ok : collect k d q cap true args = some t) (i : Calls.Oracle) :
    ∃ e ∈ t, e.2.args = args ∧ Agree e.1.length (oracle e.1) i ∧
      (∀ z ∈ t, Agree z.1.length (oracle z.1) i → z = e) ∧
      ∃ a, verify k bs {q with args, input := i} e.2.grant e.2.refusal = some a := by
  obtain ⟨es,hit,all,rfl⟩ := collected.mp ok
  obtain ⟨e,mem,same,unique,n,used,le⟩ := selected hit i
  obtain ⟨a,made,reads,ev,pass⟩ := sampled.mp used
  obtain ⟨u,again,grant,refusal,test⟩ := rowInput made reads (i := i) (same.mono le)
  let v := {q with args, input := i}
  have ran : translate k bs v = some u := (readyRow (q := v) ready).symm.trans again
  have valid : Invocation.accepts v u = true := test.trans (pass.symm.trans (all rfl e mem))
  refine ⟨(e.1,e.2.1),List.mem_map.mpr ⟨e,mem,rfl⟩,congrArg Domain.Evidence.args ev,
    same,?_,u,verified.mpr ⟨ran,?_,?_,sound ran ((validity ran).mp valid)⟩⟩
  · intro z inside agree
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp inside
    rw [unique w m agree]
  · exact (congrArg Domain.Evidence.grant ev).trans grant.symm
  · exact (congrArg Domain.Evidence.refusal ev).trans refusal.symm

theorem atCall (ok : replay k bs q limit cap ts = some d)
    {m : Goal.Meaning} (adm : Static.Admissible d.core d.fn args)
    (req : @Goal.Requires m d.core d.fn args) (i : Calls.Oracle) :
    ∃ t ∈ ts, ∃ e ∈ t, e.2.args = args ∧ Agree e.1.length (oracle e.1) i ∧
      (∀ z ∈ t, Agree z.1.length (oracle z.1) i → z = e) ∧
      ∃ a, verify k bs {q with args, input := i} e.2.grant e.2.refusal = some a := by
  obtain ⟨prep,made⟩ := replayed.mp ok
  have mem := ((Domain.inputsExact prep).2.2.2 m args).mpr ⟨adm,req⟩
  have pick : ∀ (xs : List Tuple) ys, xs.mapM (collect k d q cap true) = some ys → args ∈ xs →
      ∃ y ∈ ys, collect k d q cap true args = some y := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro ys h m
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨y,head,tail,rest,rfl⟩ := h
      rcases List.mem_cons.mp m with rfl|later
      · exact ⟨y,List.mem_cons_self,head⟩
      obtain ⟨z,inside,hit⟩ := ih _ rest later
      exact ⟨z,List.mem_cons_of_mem _ inside,hit⟩
  obtain ⟨t,h,each⟩ := pick _ _ made mem
  exact ⟨t,h,replayAt (Domain.ready prep) each i⟩

#print axioms replayAt
#print axioms atCall
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
