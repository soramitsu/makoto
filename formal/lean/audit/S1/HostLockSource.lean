import HostLockDiagnosis

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

open Simulation
variable [DecidableEq V] {C : Type} {cur : Raw.Cursor C} {p : Program}
    {b : Raw.Budget} {x : System C V} {bs : List UInt8} {fid depth : Nat}

def diagnostic (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (s : Pool V)
    (a : Answer V) (q : Raw.Config C) :=
  let e := event cur p b s a q
  refuses {s with spent := e.state.ticks} a.arg (command cur p q) e.status e.mark

theorem detect (ok : Good x.pool) (live : x.pool.stop = .live)
    (a : Answer V) {q : Raw.Config C} (found : x.stack x.pool.current.id = some q) :
    (tick cur p b c x a).pool.stop = .invalid ↔ diagnostic cur p b x.pool a q := by
  simp only [tick,live,found,diagnostic,event]
  apply invalidIff
  · exact ok
  · exact live

/-- A refusal at the active instruction is necessary and sufficient.
    In particular, a checked run cannot be rejected by a lost continuation. -/
theorem refused (ok : check bs depth fid = some p) (seed : Seed) (xs : List (Answer V)) :
    let start : System C V := initial cur p fid seed
    (run cur p b c start xs).pool.stop = .invalid ↔
      ∃ before a after q, xs = before ++ a::after ∧
        let y := run cur p b c start before
        y.pool.stop = .live ∧ y.stack y.pool.current.id = some q ∧
        diagnostic cur p b y.pool a q := by
  intro start
  constructor
  · intro invalid
    have halted : (run cur p b c start xs).pool.stop ≠ .live := by simp [invalid]
    obtain ⟨front,a,rest,_,_,_,q,parts,_,_,_,active,_,_,found,last,_⟩ :=
      terminal ok seed xs halted
    refine ⟨front,a,rest,q,parts,active,found,?_⟩
    apply (detect (invariant seed fid front) active a found (c := c)).mp
    unfold start at invalid
    rw [last] at invalid
    exact invalid
  · rintro ⟨front,a,rest,q,rfl,active,found,refusal⟩
    let y := run cur p b c start front
    have fail : (tick cur p b c y a).pool.stop = .invalid :=
      (detect (invariant seed fid front) active a found).mpr refusal
    have splitAt : run cur p b c start (front ++ a::rest) =
        run cur p b c (tick cur p b c y a) rest := by
      unfold run
      rw [List.foldl_append]
      rfl
    rw [splitAt,stopped _ _ _ _ _ _ (by simp [fail]),fail]

#print axioms detect
#print axioms refused
end Makoto.S1.Cooperative.Network.Registry.LockStack
