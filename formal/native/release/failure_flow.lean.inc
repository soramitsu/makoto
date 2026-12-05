import ControlBounds
import GuardModel

namespace Norito.Release.FailureFlow
open Norito.Native.Flow Norito.Release.Bounds Norito.Release.Guards

structure Gate where
  pc : Nat
  words : List Nat
  spill : W

-- The certified private spill contains the current Darwin process guard.
def Matches (slot : Nat) (g : Gate) (slide : W) (s : State) :=
  load64 s.mem (s.reg 29 + g.spill) = guardValue s.mem (slide + BitVec.ofNat 64 slot)

def GateReturns (slot : Nat) (g : Gate) := ∀ slide s, Matches slot g slide s →
  observes slide g.pc (decodeAll g.pc g.words) s (fun next _ => next = g.pc + 24)

def safeTargets (live : Nat → Bool) : Transfer → Bool
  | .ret => true
  | .abort => false
  | .go d => live d
  | .choose a b | .call a b => live a && live b

structure Model where
  env : Env
  live : Nat → Bool
  gate : Nat → Option Gate
  slot : Nat

def wordOK (m : Model) (pc w : Nat) : Bool :=
  !m.live pc || match m.gate pc with
    | some g => g.pc == pc && m.live (pc+24)
    | none => ((Bounds.decode m.env false 0 0 pc w).map (safeTargets m.live)).getD false

def blockOK (m : Model) (pc : Nat) : List Nat → Bool
  | [] => true
  | w::ws => wordOK m pc w && blockOK m (pc+4) ws

inductive Fetch : Nat → List Nat → Nat → Nat → Prop where
  | head : Fetch pc (w::ws) pc w
  | tail : Fetch (pc+4) ws p w → Fetch pc (h::ws) p w

theorem checkedWord {m : Model} (atWord : Fetch base code pc w)
    (checked : blockOK m base code = true) : wordOK m pc w = true := by
  induction atWord with
  | head => simp only [blockOK, Bool.and_eq_true] at checked; exact checked.1
  | tail _ ih => simp only [blockOK, Bool.and_eq_true] at checked; exact ih checked.2

inductive Code where
  | block (pc : Nat) (words : List Nat)
  | join (left right : Code)

def Code.reads : Code → Nat → Nat → Prop
  | .block base words, pc, w => Fetch base words pc w
  | .join l r, pc, w => l.reads pc w ∨ r.reads pc w

def Code.checked (m : Model) : Code → Prop
  | .block base words => blockOK m base words = true
  | .join l r => l.checked m ∧ r.checked m

theorem Code.sound (code : Code) (h : code.checked m) (fetch : code.reads pc w) :
    wordOK m pc w = true := by
  induction code with
  | block _ _ => exact checkedWord fetch h
  | join _ _ l r => exact fetch.elim (l h.1) (r h.2)

abbrev Live (m : Model) (stack : List Nat) := ∀ x ∈ stack, m.live x = true

-- The list models the current PC and all pending return addresses. A comparison
-- step executes all six guard instructions against the actual registers and memory.
inductive Step (m : Model) (imageWord : Nat → Nat → Prop) : List Nat → List Nat → Prop where
  | ordinary (fetched : imageWord pc w) (unguarded : m.gate pc = none)
      (decoded : Bounds.decode m.env false 0 0 pc w = some op) :
      Step m imageWord (pc::rest) (advance pick rest op)
  | compare (fetched : imageWord pc w) (gated : m.gate pc = some g)
      (decoded : decodeAll g.pc g.words = some ops) (admitted : Matches m.slot g slide state) :
      Step m imageWord (pc::rest) ((execute slide ops g.pc state).1 :: rest)

def Verified (m : Model) (imageWord : Nat → Nat → Prop) :=
  (∀ pc w, imageWord pc w → wordOK m pc w = true) ∧
  (∀ pc g, m.gate pc = some g → GateReturns m.slot g)

theorem stepLive {m : Model} {f} (checked : Verified m f) (step : Step m f s t)
    (initial : Live m s) : Live m t := by
  cases step with
  | @ordinary pc w op rest pick fetch ung dec =>
    have cert := checked.1 pc w fetch
    have hp := initial pc (by simp)
    have hr : Live m rest := fun x h => initial x (by simp [h])
    simp only [wordOK, hp, Bool.not_true, Bool.false_or, ung, dec, Option.map_some,
      Option.getD_some] at cert
    cases op <;> cases pick <;> simp_all [safeTargets, advance, Live]
  | @compare pc w g ops slide state rest fetch gate dec ok =>
    have hp := initial pc (by simp)
    have cert := checked.1 pc w fetch
    simp only [wordOK, hp, Bool.not_true, Bool.false_or, gate, Bool.and_eq_true, beq_iff_eq] at cert
    obtain ⟨actual, defn, result⟩ := checked.2 pc g gate slide state ok
    rw [dec] at defn
    cases defn
    rw [result, cert.1]
    intro x mem
    rcases List.mem_cons.mp mem with h | h
    · simpa [h] using cert.2
    · exact initial x (by simp [h])

inductive Runs (m : Model) (f : Nat → Nat → Prop) : List Nat → List Nat → Prop where
  | start : Runs m f s s
  | more : Runs m f s t → Step m f t u → Runs m f s u

theorem reachableLive {m : Model} {f} (checked : Verified m f) (run : Runs m f s t)
    (initial : Live m s) : Live m t := by
  induction run with
  | start => exact initial
  | more _ step ih => exact stepLive checked step ih

theorem noFailure {m : Model} {f} (checked : Verified m f) (run : Runs m f s (pc::rest))
    (initial : Live m s) (fetch : f pc w) (ordinary : m.gate pc = none) :
    Bounds.decode m.env false 0 0 pc w ≠ some .abort := by
  intro abort
  have hp := reachableLive checked run initial pc (by simp)
  have cert := checked.1 pc w fetch
  simp [wordOK, hp, ordinary, abort, safeTargets] at cert
end Norito.Release.FailureFlow
