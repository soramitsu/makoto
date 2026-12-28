import HostParent
import CallNesting

/-! A returning step uses the ordinary return instruction, so no
    conditional or switching advice can reach the parent at that edge. -/
namespace Makoto.S1.HostLive.Machine.Nest
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {k : StmtKind} {s : Memory obs}
  {d : Machine.Change obs} {e : Calls.Change} {v : Raw.Full.Value}
  {t : Calls.State} {C : Type} {cur : Raw.Cursor C}

private theorem returned (ran : Calls.perform p t k = .ok e) (ret : e.result = some v) :
    e.advice = {} := by
  simp only [Calls.perform,bindOk,mustOk,reqOk] at ran
  obtain ⟨g,fn,_,valid,did⟩ := ran
  split at did
  · have none := (Calls.Nest.reaching ⟨t.live,[],none⟩ did).1
    rw [none] at ret; contradiction
  · rename_i arg
    cases arg with
    | none => exact (Calls.answerStack did).1
    | some a =>
      simp only [bindOk,mustOk,Prod.exists] at did
      obtain ⟨_,_,_,done⟩ := did
      exact (Calls.answerStack done).1
  · rename_i _ notReturn
    simp only [bindOk,pureOk] at did
    obtain ⟨r,ok,rfl⟩ := did
    letI : Raw.Full.Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => True⟩
    have none := Raw.Full.Goal.noResult' notReturn ok
    simp [none] at ret

private theorem performedReturn (ok : perform p s k = .ok d) (ret : d.result = some v) :
    d.advice = {} := by
  unfold perform at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> cases ok
    contradiction
  · unfold ordinary at ok
    split at ok <;> try contradiction
    rename_i e ran
    cases ok
    exact returned ran ret

theorem advice {stack : Raw.Spine C}
    (ok : effectAt cur (engine obs) p f s stack = .ok d) (ret : d.result = some v) :
    d.advice = {} := by
  cases stack with
  | nil => contradiction
  | cons head rest =>
    cases head with
    | block w =>
      simp only [effectAt] at ok
      split at ok
      · exact performedReturn ok ret
      · cases ok; contradiction
    | loop l phase b =>
      cases phase with
      | top | body => cases ok; contradiction
      | head =>
        change ordinary s (Calls.branch s.calls l.cond) = .ok d at ok
        unfold ordinary at ok
        split at ok <;> try contradiction
        rename_i e ran
        cases ok
        have none := (Calls.Nest.branching ⟨s.calls.live,[],none⟩ ran).1
        simp [none] at ret

theorem spent (up c : Raw.Config C) (b : Raw.Budget) :
    Raw.Full.spent cur (Raw.Nesting.budget up b) (Raw.Nesting.lift false up c) =
      Raw.Full.spent cur b c := by
  simp [Raw.Full.spent,Raw.Nesting.lift,Raw.Nesting.budget,Raw.Nesting.locked]

end Makoto.S1.HostLive.Machine.Nest
