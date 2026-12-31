import HostLockDetector

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

open Simulation
variable [DecidableEq V] {C : Type} {cur : Raw.Cursor C} {p : Program}
    {b : Raw.Budget} {bs : List UInt8} {fid depth : Nat}

def Accounted (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (fid : Nat) (seed : Seed) (xs : List (Answer V)) :=
  let start : System C V := initial cur p fid seed
  let z := run cur p b c start xs
  Good z.pool ∧
    ((∃ entry ds result, Raw.beginAt cur p fid = some entry ∧
        Tasks.Selection.Terminal.Replay (model cur p b)
          (Tasks.initial 0 ⟨entry,none⟩) ds result ∧ Agrees z result ∧
        (z.pool.stop = .live → ds.length = 2*xs.length)) ∨
     (∃ before a after entry ds t q, xs = before ++ a::after ∧
        Raw.beginAt cur p fid = some entry ∧
        Tasks.Selection.Terminal.Replay (model cur p b)
          (Tasks.initial 0 ⟨entry,none⟩) ds (.running t) ∧
        ds.length = 2 * before.length ∧
        let y := run cur p b c start before
        y.pool.stop = .live ∧ Matches y t ∧
        t.tasks.read y.pool.current.id = some (.live 0 ⟨q,none⟩) ∧
        z = tick cur p b c y a ∧
        let op := command cur p q
        let e := event cur p b y.pool a q
        let flagged := reject {y.pool with spent := e.state.ticks} a.arg op e.status e.mark
        ((z.pool.stop = .invalid ∧ flagged = true) ∨
         (z.pool.stop = .deadlock ∧ flagged = false ∧ Cause a.arg op z.pool))))

theorem accounted (ok : check bs depth fid = some p) (seed : Seed) (xs : List (Answer V)) :
    Accounted cur p b c fid seed xs := by
  let z := run cur p b c (initial cur p fid seed) xs
  refine ⟨invariant seed fid xs,?_⟩
  by_cases supported : Supported z
  · exact .inl ((selectors ok seed xs).mp supported)
  have halt : z.pool.stop ≠ .live := by
    intro live
    exact supported (by simp [Supported,live])
  obtain ⟨before,a,after,entry,ds,t,q,parts,hit,play,len,active,same,seen,found,last,pass⟩ :=
    terminal ok seed xs halt
  refine .inr ⟨before,a,after,entry,ds,t,q,parts,hit,play,len,active,same,seen,last,?_⟩
  have test := detect (cur := cur) (b := b) (p := p) (c := c)
    (invariant seed fid before) active a found
  by_cases invalid : z.pool.stop = .invalid
  · left
    refine ⟨invalid,(rejectIff _ _ _ _ _).mpr (test.mp ?_)⟩
    rw [← last]
    exact invalid
  · have stuck : z.pool.stop = .deadlock := by
      apply Classical.byContradiction
      exact fun h => supported ⟨invalid,h⟩
    right
    refine ⟨stuck,?_,pass.2 stuck⟩
    apply Bool.eq_false_iff.mpr
    intro flag
    apply invalid
    unfold z
    rw [last]
    exact test.mpr ((rejectIff _ _ _ _ _).mp flag)

#print axioms accounted
end Makoto.S1.Cooperative.Network.Registry.LockStack
