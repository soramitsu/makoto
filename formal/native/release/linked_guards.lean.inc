import FailureExcluded

namespace Norito.Release.LinkedGuards
open Norito.Native.Flow Norito.Release.Guards Norito.Release.FailureFlow Norito.Release.Bounds

def blockWord (pc : Nat) : Nat → List Nat → Option Nat
  | _, [] => none
  | base, w::ws => if pc = base then some w else blockWord pc (base+4) ws

theorem blockFetched {pc base w : Nat} {ws : List Nat} (h : blockWord pc base ws = some w) :
    Fetch base ws pc w := by
  induction ws generalizing base with
  | nil => simp [blockWord] at h
  | cons a ws ih =>
    simp only [blockWord] at h
    split at h
    · rename_i eq
      cases eq
      cases h
      exact .head
    · exact .tail (ih h)

def start : Code → Nat
  | .block base _ => base
  | .join left _ => start left

def word (pc : Nat) : Code → Option Nat
  | .block base ws => blockWord pc base ws
  | .join left right => if pc < start right then word pc left else word pc right

theorem fetched {c : Code} (h : word pc c = some w) : c.reads pc w := by
  induction c with
  | block base ws => exact blockFetched h
  | join left right leftIH rightIH =>
    simp only [word] at h
    split at h
    · exact Or.inl (leftIH h)
    · exact Or.inr (rightIH h)

def readWords (code : Code) (pc : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | n+1 => do return (← word pc code) :: (← readWords code (pc+4) n)

-- Every protected body supplies the original entry proof's normal-return observation.
def AfterBody (g : Gate) (slide : W) (s : State) : Prop :=
  observes slide g.pc (decodeAll g.pc g.words) s
    (fun dst last => dst = g.pc+24 ∧ last.mem = s.mem)

-- Fetch the protected epilogue from the same linked text as each ordinary instruction.
inductive RealStep (m : Model) (c : Code) : List Nat → List Nat → Prop where
  | ordinary (fetch : word pc c = some w) (unguarded : m.gate pc = none)
      (decoded : Bounds.decode m.env false 0 0 pc w = some op) :
      RealStep m c (pc::rest) (advance pick rest op)
  | compare (gated : m.gate pc = some g) (fetch : readWords c pc 6 = some raw)
      (decoded : decodeAll pc raw = some ops) (body : AfterBody g slide s) :
      RealStep m c (pc::rest) ((execute slide ops pc s).1 :: rest)

inductive RealRun (m : Model) (c : Code) : List Nat → List Nat → Prop where
  | start : RealRun m c s s
  | more : RealRun m c s t → RealStep m c t u → RealRun m c s u

def Located (m : Model) (c : Code) := ∀ pc g, m.gate pc = some g →
  g.pc = pc ∧ readWords c pc 6 = some g.words ∧
  ∀ slide s, AfterBody g slide s → Matches m.slot g slide s

theorem stepInModel (locations : Located m c) (step : RealStep m c s t) :
    Step m c.reads s t := by
  cases step with
  | ordinary fetch ung dec => exact .ordinary (fetched fetch) ung dec
  | @compare pc g raw ops slide s rest gate fetch dec body =>
    obtain ⟨site, words, matched⟩ := locations pc g gate
    rw [fetch] at words
    cases Option.some.inj words
    obtain ⟨w, hw⟩ : ∃ w, word pc c = some w := by
      cases h : word pc c with
      | none => simp [readWords,h] at fetch
      | some w => exact ⟨w,rfl⟩
    subst pc
    exact .compare (fetched hw) gate dec (matched slide s body)

theorem runInModel (locations : Located m c) (run : RealRun m c s t) : Runs m c.reads s t := by
  induction run with
  | start => exact .start
  | more _ step ih => exact .more ih (stepInModel locations step)
end Norito.Release.LinkedGuards
