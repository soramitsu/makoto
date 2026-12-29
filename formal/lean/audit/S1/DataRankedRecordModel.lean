import DataRankedRecordBody

/-! Supply record invariants on the negative tail and interpret
    the original declarations under earlier equations. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Records
open Schema
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Program} {M : Meaning} {n i : Nat} {large : Bool} {f : SpecFn} {c : Iteration.Code}

def invariant (read : Iteration.read p i f = some c)
    (ok : accepts p n i large c.bind c.step = true)
    (sat : Extend.Holds p (Prefix.fixed i) M) :
    Iteration.Closed p f c M where
  pool := fun xs => pool p n large (arg xs 0)
  seed := fun xs => record large (arg xs 0) (Vectors.seed n)
  start := fun _ => available _ _ _ _
  step := by
    intro xs _ y member
    have valid := (Option.filter_eq_some_iff.mp read).2
    simp only [Iteration.safe,Bool.and_eq_true,decide_eq_true_eq] at valid
    have head := (FiniteChain.given3 valid.1.1 xs).1
    apply closed ok sat
    · exact head
    · change y ∈ pool p n large (arg xs 0) at member
      simpa only [View.bind,if_true] using member

def check (n : Nat) (p : Program) (i : Nat) (f : SpecFn) : Bool :=
  (Iteration.read p i f).any fun c =>
    accepts p n i false c.bind c.step || accepts p n i true c.bind c.step

theorem works (ok : check n p i f = true) (sat : Extend.Holds p (Prefix.fixed i) M) :
    Iteration.Works p i f M := by
  obtain ⟨code,read,choose⟩ := (Option.any_eq_true ..).mp ok
  rcases Bool.or_eq_true_iff.mp choose with a | b
  · exact Iteration.works read (invariant read a sat)
  · exact Iteration.works read (invariant read b sat)

def accepted (n : Nat) : Sequential.Check :=
  fun p i f => Iteration.accepts n p i f || check n p i f

theorem sound (ok : accepted n p i f = true) (sat : Extend.Holds p (Prefix.fixed i) M) :
    Iteration.Works p i f M := by
  rcases Bool.or_eq_true_iff.mp ok with prior | fresh
  · exact Iteration.sound n prior M
  · exact works fresh sat

#print axioms works
#print axioms sound
end Makoto.S1.Raw.Full.Goal.Ranked.Records
