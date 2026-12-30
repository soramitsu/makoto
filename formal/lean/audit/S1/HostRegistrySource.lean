import HostRegistryStep
import DataBytes

/-! The only entry requirements are executable. They do not mention
    the chosen schedule, a reachable state or the supplied answers. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}
open Schema
variable {p : Program} {C : Type} {cur : Raw.Cursor C} {cfg : Raw.Config C}
    {k : Raw.Spine C} {l : Raw.Loop} {b : Raw.Budget} {a : Raw.Advice}

variable {bs : List UInt8} {n fid : Nat}

def check (bytes : List UInt8) (depth fid : Nat) : Option Program := do
  let p ← Raw.decodeAll bytes
  guard (checks p depth && defined p fid)
  return p

theorem accepted (ok : check bs n fid = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Closed p ∧ defined p fid := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    guard,Bool.and_eq_true] at ok
  obtain ⟨q,read,_,yes,rfl⟩ := ok
  split at yes
  · rename_i h
    exact ⟨Raw.uniqueAt read,closed n h.1,h.2⟩
  · contradiction

variable [DecidableEq V]

def Ready (cur : Raw.Cursor C) (p : Program) (x : System C V) :=
  Backed x ∧ Tracked cur p x ∧
  (∃ y, x.stack x.pool.current.id = some y ∧ Control cur p y) ∧
  ∀ t ∈ x.pool.rest, t.status.result = none →
    t.status.id ≠ x.pool.current.id ∧ ∃ y, x.stack t.status.id = some y ∧ Control cur p y

theorem ready (ok : check bs n fid = some p) (seed : Seed) (xs : List (Answer V))
    (live : (run cur p b c (initial cur p fid seed) xs).pool.stop = .live) :
    Ready cur p (run cur p b c (initial cur p fid seed) xs) := by
  obtain ⟨_,good,entry⟩ := accepted ok
  have startOk : (Raw.beginAt cur p fid).isSome := Option.isSome_iff_exists.mpr (definedAt.mp entry)
  obtain ⟨births,track⟩ := launches (cur := cur) (b := b) (c := c) good (trackedStart good fid seed) xs
  have backed := runBacked (start fid seed startOk) births live
  obtain ⟨y,seen⟩ := current backed
  refine ⟨backed,track,⟨y,seen,track _ _ seen⟩,?_⟩
  intro t mem h
  obtain ⟨other,z,stack⟩ := waiting backed t mem h
  exact ⟨other,z,stack,track _ _ stack⟩

theorem verified (ok : check bs n fid = some p) (b : Raw.Budget) (c : Codes V)
    (seed : Seed) (xs : List (Answer V)) :
    let actual := run Raw.machine p b c (initial Raw.machine p fid seed) xs
    let model := run Raw.source p b c (initial Raw.source p fid seed) xs
    observe Raw.machine actual = model ∧
    (actual.pool.stop = .live → Ready Raw.machine p actual ∧ Ready Raw.source p model) := by
  have eq := fromEntry p b c fid seed xs
  refine ⟨eq,?_⟩
  intro live
  refine ⟨ready ok seed xs live,ready ok seed xs ?_⟩
  rw [← eq]
  exact live

#print axioms accepted
#print axioms ready
#print axioms verified
end Makoto.S1.Cooperative.Network.Registry
