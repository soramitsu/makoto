import HostScheduleTrace

/-! Start from a single decoded task. Each finite live prefix
    determines one reachable pool in the control projection. The
    abstract table can keep already completed workers, but the sets
    and continuations of all live tasks agree exactly. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

variable {bytes : List UInt8} {fid depth : Nat} [DecidableEq V]

omit [DecidableEq V] in
theorem liveSlot (same : Matches x t) (i : Nat) (q : Raw.Config C) :
    t.tasks.read i = some (.live 0 ⟨q,none⟩) ↔ x.stack i = some q := by
  have eq := same.2 i
  cases inTable : t.tasks.read i with
  | none =>
    rw [inTable] at eq
    cases hit : x.stack i <;> simp [view,hit] at eq ⊢
  | some entry =>
    rw [inTable] at eq
    cases entry with
    | done =>
      cases hit : x.stack i <;> simp [view,hit] at eq ⊢
    | live tag task =>
      cases hit : x.stack i <;> simp [view,hit,running] at eq ⊢
      grind

omit [DecidableEq V] in
theorem allLive (same : Matches x t) (i tag : Nat) (job : Job C V)
    (hit : t.tasks.read i = some (.live tag job)) :
    tag = 0 ∧ job.reply = none ∧ x.stack i = some job.state := by
  have eq := same.2 i
  rw [hit] at eq
  cases h : x.stack i <;> simp [h,view,running] at eq
  simp [eq.1,eq.2]

theorem projection (ok : check bytes depth fid = some p) (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    let endPool := run cur p b c (initial cur p fid seed) xs
    let m : Model C V := model cur p b
    ∃ entry t, Raw.beginAt cur p fid = some entry ∧
      Steps m (2*xs.length) (first entry) t ∧
      Tasks.Reachable m (Tasks.initial 0 ⟨entry,none⟩) (.running t) ∧
      Matches endPool t ∧
      (∀ i, (∃ q, t.tasks.read i = some (.live 0 ⟨q,none⟩)) ↔ Pending (full endPool.pool) i) ∧
      (∀ i tag job, t.tasks.read i = some (.live tag job) →
        tag = 0 ∧ job.reply = none ∧ endPool.stack i = some job.state) := by
  obtain ⟨_,good,root⟩ := accepted ok
  obtain ⟨entry,begins⟩ := (definedAt (cur := cur)).mp root
  have rootReady : Ready cur p (initial cur p fid seed : System C V) :=
    ready (b := b) (c := c) ok seed [] rfl
  obtain ⟨u,steps,last⟩ := trace (initialTable seed begins) good rootReady xs live
  have agreement := (registry ok seed xs live).2.1
  refine ⟨entry,u,begins,steps,path steps,last,?_,allLive last⟩
  intro i
  simp only [liveSlot last,← agreement,Option.isSome_iff_exists]

#print axioms liveSlot
#print axioms allLive
#print axioms projection
end Makoto.S1.Cooperative.Network.Registry.Simulation
