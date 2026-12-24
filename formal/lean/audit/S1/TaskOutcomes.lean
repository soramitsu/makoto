import TaskExtract

/-! Both results are realized by the projected procedures. -/

namespace Makoto.S1.TaskProgram

open Stacks Tasks

variable {p : Plan}

private def cont (p : Plan) : Code Slot Nat :=
  .branch success (.seq (.act (effect p)) (.ret read)) (.ret (fun _ => p.fallback))

private theorem forward {a b c : State Frame Nat Fault}
    (one : Step (model p) a b) (tail : Reachable (model p) b c) :
    Reachable (model p) a c := by
  induction tail with
  | refl => exact .step .refl one
  | step _ edge ih => exact .step ih edge

private theorem scheduled {r : Pool Frame Nat} {i t : Nat} {q : Frame}
    {a : Request Slot Nat} {out : State Frame Nat Fault}
    (dispatches : (model p).dispatch q = a) (active : r.tasks.read i = some (.live t q))
    (fire : Fire (model p) r i t a out) :
    Step (model p) (.running r) out := by
  subst a
  exact .schedule active fire

private theorem spawn_request (p : Plan) :
    (model p).dispatch (.go .idle (.act (effect p)) (.rest (cont p) .root)) =
      .spawn 2 (start (program p) 1 .idle) (resume (.rest (cont p) .root) ∘ Slot.attempt) := by
  simp only [model,machine]
  rw [dispatch]
  simp only [driver]
  rfl

private theorem join_request (p : Plan) :
    (model p).dispatch (.go (.attempt (some 2)) (.act (effect p)) (.rest (.ret read) .root)) =
      .join 2 2 (resume (.rest (.ret read) .root) ∘ Slot.result) := by
  simp only [model,machine]
  rw [dispatch]
  simp only [driver]
  rfl

theorem refused (p : Plan) :
    Reachable (model p) (boot p) (.exit p.fallback) := by
  refine forward (.schedule (i := 1) (t := 0) (q := start (program p) 0 .idle) rfl .next) ?_
  refine forward (scheduled (i := 1) (t := 0) (spawn_request p) rfl .spawnNo) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .pop (.attempt none) .next (.rest (cont p) .root)) rfl .next) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .go (.attempt none) (cont p) .root) rfl .next) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .go (.attempt none) (.ret (fun _ => p.fallback)) .root) rfl .next) ?_
  exact .step .refl (.schedule (i := 1) (t := 0)
    (q := .pop (.attempt none) (.ret p.fallback) .root) rfl (.exit rfl))

theorem joined (p : Plan) :
    Reachable (model p) (boot p) (.exit p.value) := by
  refine forward (.schedule (i := 1) (t := 0) (q := start (program p) 0 .idle) rfl .next) ?_
  refine forward (scheduled (i := 1) (t := 0) (spawn_request p) rfl .spawnYes) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .pop (.attempt (some 2)) .next (.rest (cont p) .root)) rfl .next) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .go (.attempt (some 2)) (cont p) .root) rfl .next) ?_
  refine forward (.schedule (i := 1) (t := 0) (q :=
    .go (.attempt (some 2)) (.seq (.act (effect p)) (.ret read)) .root) rfl .next) ?_
  refine forward (.schedule (i := 2) (t := 2)
    (q := start (program p) 1 .idle) rfl .next) ?_
  refine forward (.schedule (i := 2) (t := 2)
    (q := .pop .idle (.ret p.value) .root) rfl (.finish (by decide))) ?_
  refine forward (scheduled (i := 1) (t := 0) (join_request p) rfl (.join (x := p.value) rfl)) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .pop (.result p.value) .next (.rest (.ret read) .root)) rfl .next) ?_
  refine forward (.schedule (i := 1) (t := 0)
    (q := .go (.result p.value) (.ret read) .root) rfl .next) ?_
  exact .step .refl (.schedule (i := 1) (t := 0)
    (q := .pop (.result p.value) (.ret p.value) .root) rfl (.exit rfl))

theorem outcomes {q : Schema.Program} (checked : extract q = some p) (v : Nat) :
    Interprets q (.exit v) ↔ v = p.fallback ∨ v = p.value := by
  refine ⟨checked_result checked,?_⟩
  rintro (rfl | rfl)
  · exact ⟨p,checked,refused p⟩
  · exact ⟨p,checked,joined p⟩

end Makoto.S1.TaskProgram
