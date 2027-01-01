import HostReapExact

/-! The same trace has an exact task table at every cut and executable selectors. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable [DecidableEq V] {n : Nat}

theorem cut {xs ys : List (Answer V)} (scheduled : Trace cur p b c x t (xs ++ ys) n u) :
    ∃ k j w, n = k + j ∧ Trace cur p b c x t xs k w ∧
      CompleteTable (run cur p b c x xs) w ∧ Trace cur p b c (run cur p b c x xs) w ys j u := by
  induction xs generalizing x t n with
  | nil =>
    have same : Exact x t := by
      cases scheduled with
      | done h => exact h
      | step h _ _ _ _ => exact h
    exact ⟨0,n,t,by simp,.done same,table same,scheduled⟩
  | cons a xs ih =>
    rw [List.cons_append] at scheduled
    cases scheduled with
    | @step _ _ _ _ _ _ count _ same active ticked ok tail =>
      obtain ⟨k,j,w,total,front,exactNow,suffix⟩ := ih tail
      exact ⟨count+k,j,w,by omega,.step same active ticked ok front,exactNow,suffix⟩

open Tasks.Selection.Terminal

theorem checked {bs : List UInt8} {fid depth : Nat} (ok : check bs depth fid = some p)
    (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    let start := initial cur p fid seed
    ∃ entry ds k u, Raw.beginAt cur p fid = some entry ∧
      ds.length = 2*(xs.length+k) ∧ Trace cur p b c start (first entry) xs k u ∧
      Replay (machine cur p b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running u) ∧
      CompleteTable (run cur p b c start xs) u := by
  obtain ⟨_,good,root⟩ := accepted ok
  obtain ⟨entry,begins⟩ := (definedAt (cur := cur)).mp root
  have startOk : Ready cur p (initial cur p fid seed : System C V) :=
    ready (b := b) (c := c) ok seed [] rfl
  obtain ⟨k,u,trace⟩ := simulate (freshStart seed begins) good startOk xs live
  obtain ⟨stepsNow,final⟩ := witnessed trace
  obtain ⟨ds,size,replay⟩ := history stepsNow
  exact ⟨entry,ds,k,u,begins,size,trace,replay,table final⟩

#print axioms cut
#print axioms checked
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
