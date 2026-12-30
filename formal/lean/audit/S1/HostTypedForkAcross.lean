import HostTypedForkLocal
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C S V E : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {f : Func} {s t : S}
    {eng : Raw.Full.Engine S V E} {n : Nat}


def Here (x : System C V) (q : Raw.Config C) :=
  x.pool.stop = .live ∧ x.stack x.pool.current.id = some q ∧ x.pool.spent = q.ticks

theorem current {x : System C V} (atQ : Here x cfg) :
    active x.pool x.stack cfg = x := by
  cases x with
  | mk pool stack =>
    obtain ⟨_,hit,spent⟩ := atQ
    simp only at spent hit
    simp only [active,← spent]
    congr 1
    funext i
    split
    · subst i
      exact hit.symm
    · rfl

theorem there {pool : Pool V} {stacks : Nat → Option (Raw.Config C)}
    (live : pool.stop = .live) : Here (active pool stacks cfg) cfg :=
  ⟨live,by simp [active],rfl⟩

variable [DecidableEq V]

theorem progress {x : System C V} (atQ : Here x cfg) (law : Raw.Full.Lawful eng)
    (localOps : Local cur eng p f) (path : Raw.Full.Live cur eng p f b n cfg s last t)
    (codes : Codes V) (idle : V) :
    ∃ xs : List (Answer V), xs.length = n ∧ LocalSteps cur p b codes x xs ∧
      Here (run cur p b codes x xs) last := by
  obtain ⟨xs,len,steps,ran⟩ := localTrace law localOps path x.pool x.stack atQ.1 codes idle
  rw [current atQ] at steps ran
  refine ⟨xs.map (encode idle), by simp [len],steps,?_⟩
  rw [ran]
  exact there atQ.1

theorem append {x : System C V} {codes : Codes V} {xs ys : List (Answer V)}
    (early : LocalSteps cur p b codes x xs)
    (late : LocalSteps cur p b codes (run cur p b codes x xs) ys) :
    LocalSteps cur p b codes x (xs ++ ys) := by
  induction xs generalizing x with
  | nil => exact late
  | cons a as ih => exact ⟨early.1,ih early.2 late⟩

#print axioms current
#print axioms there
#print axioms progress
#print axioms append
end Makoto.S1.Cooperative.Network.Typed.Fork
