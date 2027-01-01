import HostReapSegment

/-! One chain of exact tables, including every intermediate live boundary. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable [DecidableEq V]

inductive Trace (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) : System C V → Table C V → List (Answer V) → Nat → Table C V → Prop where
  | done {x : System C V} {t : Table C V} : Exact x t → Trace cur p b c x t [] 0 t
  | step {x : System C V} {t u w : Table C V} {a : Answer V} {xs : List (Answer V)}
      {k n : Nat} : Exact x t → x.pool.stop = .live →
      Segment cur p b x (tick cur p b c x a) a t u k →
      Backed (tick cur p b c x a) → Trace cur p b c (tick cur p b c x a) u xs n w →
      Trace cur p b c x t (a::xs) (k+n) w

variable {xs : List (Answer V)} {n : Nat}

theorem witnessed (proof : Trace cur p b c x t xs n u) :
    Steps (machine cur p b) (2*(xs.length+n)) t u ∧ Exact (run cur p b c x xs) u := by
  induction proof with
  | done same => exact ⟨.done _,same⟩
  | @step _ _ _ _ _ rest k count _ _ ticked backed _ ih =>
    have path := appendSteps (steps backed ticked) ih.1
    refine ⟨?_,ih.2⟩
    rw [List.length_cons,show 2*(rest.length + 1 + (k+count)) =
      2*(1+k) + 2*(rest.length+count) by omega]
    exact path

theorem simulate (same : Exact x t) (good : Closed p) (ok : Ready cur p x)
    (xs : List (Answer V)) (live : (run cur p b c x xs).pool.stop = .live) :
    ∃ n u, Trace cur p b c x t xs n u := by
  induction xs generalizing x t with
  | nil => exact ⟨0,t,.done same⟩
  | cons a xs ih =>
    have active : x.pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    change (run cur p b c (tick cur p b c x a) xs).pool.stop = .live at live
    have next : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    obtain ⟨k,u,part,tidy⟩ := segment same.1 same.2.1 good ok active next
    obtain ⟨born,track⟩ := tracking (b := b) (c := c) good ok.2.1 a
    have backed := tickBacked ok.1 born next
    have readyNext : Ready cur p (tick cur p b c x a) := by
      obtain ⟨v,found⟩ := current backed
      refine ⟨backed,track,⟨v,found,track _ _ found⟩,?_⟩
      intro thread mem unfinished
      obtain ⟨ne,v,hit⟩ := waiting backed thread mem unfinished
      exact ⟨ne,v,hit,track _ _ hit⟩
    obtain ⟨n,w,tail⟩ := ih tidy readyNext live
    exact ⟨k+n,w,.step same active part backed tail⟩

#print axioms witnessed
#print axioms simulate
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
