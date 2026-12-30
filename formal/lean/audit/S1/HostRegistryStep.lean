import HostRegistryControl

/-! Every statement fetched by either cursor remains covered by the
    structural scan. In particular the scheduler cannot request the
    creation of a stack for a missing or external function. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}
open Schema
variable {p : Program} {C : Type} {cur : Raw.Cursor C} {cfg : Raw.Config C}
    {k : Raw.Spine C} {l : Raw.Loop} {b : Raw.Budget} {a : Raw.Advice}

theorem advancing (good : Closed p) (ok : Control cur p cfg) :
    Control cur p (Raw.step cur p b a cfg).state ∧
      ∀ i, command cur p cfg = .spawn i → defined p i := by
  have stack := ok.1
  unfold Raw.step command
  cases path : cfg.live.stack with
  | nil => exact ⟨ok,by simp⟩
  | cons u tail =>
    rw [path] at stack
    obtain ⟨part,rest⟩ := push.mp stack
    cases u with
    | loop loop phase first =>
      exact ⟨looping ok rest part phase,by simp⟩
    | block pc =>
      simp only [Raw.dispatch]
      cases found : cur.fetch pc with
      | none => exact ⟨⟨rest,ok.2⟩,by simp⟩
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        have h := cur.current pc
        rw [found] at h
        have shape : cur.rest pc = stmt :: cur.rest next := by
          cases eq : cur.rest pc <;> simp [eq,Raw.uncons] at h <;> simp [h.1,h.2]
        change Clear p (cur.rest pc) at part
        rw [shape] at part
        obtain ⟨tailOk,legal,canStart⟩ := inspected good part a
        refine ⟨?_,canStart⟩
        simp only [Raw.fetch]
        split
        · exact ok
        · split
          · exact ⟨push.mpr ⟨tailOk,rest⟩,ok.2⟩
          · apply acting _ _ legal
            exact ⟨push.mpr ⟨tailOk,rest⟩,ok.2⟩

variable {x : System C V}

def Tracked (cur : Raw.Cursor C) (p : Program) (x : System C V) :=
  ∀ i y, x.stack i = some y → Control cur p y

theorem trackedStart (good : Closed p) (fid : Nat) (seed : Seed) :
    Tracked cur p (initial cur p fid seed : System C V) := by
  intro i y hit
  simp only [initial] at hit
  split at hit
  · exact firstControl good hit
  · contradiction

variable [DecidableEq V]

theorem tracking (good : Closed p) (track : Tracked cur p x) (a : Answer V) :
    Launch cur p b c x a ∧ Tracked cur p (tick cur p b c x a) := by
  have ready (y : Raw.Config C) (atHead : x.stack x.pool.current.id = some y) :=
    advancing (cfg := {y with ticks := x.pool.spent}) (b := b)
      (a := advise x.pool a (command cur p y)) good (track _ y atHead)
  constructor
  · intro _ y hit
    dsimp only
    intro fid spawn _
    exact Option.isSome_iff_exists.mpr (definedAt.mp ((ready y hit).2 fid spawn))
  · unfold tick
    split
    · split
      · exact track
      · rename_i y hit
        intro i v found
        simp only [commit,stacks] at found
        split at found
        · split at found
          · contradiction
          · cases found
            exact (ready y hit).1
        · split at found
          · split at found
            · exact firstControl good found
            · exact track _ _ found
          · exact track _ _ found
    · exact track

theorem launches (good : Closed p) (track : Tracked cur p x) (xs : List (Answer V)) :
    Births cur p b c x xs ∧ Tracked cur p (run cur p b c x xs) := by
  induction xs generalizing x with
  | nil => exact ⟨trivial,track⟩
  | cons a xs ih =>
    obtain ⟨birth,next⟩ := tracking (b := b) (c := c) good track a
    obtain ⟨rest,done⟩ := ih next
    exact ⟨⟨birth,rest⟩,done⟩

#print axioms advancing
#print axioms trackedStart
#print axioms tracking
#print axioms launches
end Makoto.S1.Cooperative.Network.Registry
