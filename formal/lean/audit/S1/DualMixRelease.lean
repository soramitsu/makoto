import DualMixReplay
import DualMixValid
import ForestOrder

/-! Relate the complete ordered inventory for both functions to the
arithmetic proof and execution of the actual mixed plans. -/
namespace Makoto.S1.DualMix
open Projection Windows
open Forest (State Roots)

variable {bytes : CoreBytes.Bytes} {q : Shape} {v : Inventory} {p : Schema.Program}

theorem matches_iff (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Corners := by
  rw [← seen.raw,Shape.corners_iff (projected source).1]

theorem matches_safe (source : CoreBytes.Projected bytes decode q) (seen : Matches q v) :
    Valid v.rows ↔ q.Safe := by
  rw [← seen.raw,Shape.valid_iff (projected source).1]

def arithmeticIds : List String :=
  (List.range 6).map fun j => "main::fill#s" ++ toString j ++ ".overflow.1"

theorem Connected.order (link : Connected p) (seen : Matches q v) :
    v.rows.map Row.id = Forest.helperIds ++ arithmeticIds ++
      (Forest.callSites p).flatMap (fun s => Forest.callIds (s.site,Forest.binding p s)) := by
  have eq := congrArg (List.flatMap Forest.callIds) link
  simp only [List.flatMap_map] at eq
  rw [← seen.raw,eq]
  rfl

structure Execution (bytes : CoreBytes.Bytes) (q : Shape) (v : Inventory)
    (p : Schema.Program) : Prop where
  schema : CoreBytes.Projected bytes Schema.decode p
  shape : interpret p = some q
  inventory : Matches q v
  sites : Connected p
  ordered : v.rows.map Row.id = Forest.helperIds ++ arithmeticIds ++
    (Forest.callSites p).flatMap (fun s => Forest.callIds (s.site,Forest.binding p s))
  replayed : replay p = run
  correct : q.Correct

theorem decoded_execution (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∃ p, Execution bytes q v p := by
  obtain ⟨bound,p,schema,shape,sites⟩ := projected source
  exact ⟨p,schema,shape,seen,sites,sites.order seen,replay_eq shape sites,
    Shape.correct bound ((matches_safe source seen).mp valid)⟩

def initial (a : Roots) (start x i j finish k d : Int) : Frame := fun r =>
  if r < 3 then some (.array (a r)) else
  match r with
  | 3 => some (.num .i64 start)
  | 4 => some (.num .u8 x)
  | 5 => some (.num .i64 i)
  | 6 => some (.num .i64 j)
  | 7 => some (.num .i64 finish)
  | 8 => some (.num .i64 k)
  | 9 => some (.num .i64 d)
  | _ => none

theorem Execution.initial (h : Execution bytes q v p) (oracle : Heap.Oracle) (c : Nat)
    (a : Roots) (start x i j finish k d : Int)
    (len : ∀ r, r < 3 → (a r).length = q.n)
    (typed : ∀ r, r < 3 → Forest.Bytes (a r)) (small : Ty.u8.Fits x)
    (input : q.domain.Input start i j finish k d) :
    let s := DualMix.initial a start x i j finish k d
    ∃ t, replay p oracle s c = some (t,c+1) ∧
      State [q.n,q.n,q.n] t (changed (oracle c) (start+i*j).toNat x a) ∧ FrameOK s t ∧
      ∀ r, 10 ≤ r → t r = none ∨ ∃ v : Scalar, t r = some (.scalar v) := by
  rw [h.replayed]
  intro s
  have base : State [q.n,q.n,q.n] s a := by
    refine ⟨fun _ lt => if_pos lt,?_,typed⟩
    intro r lt
    rw [len _ lt]
    have : r = 0 ∨ r = 1 ∨ r = 2 := by simp at lt; omega
    rcases this with rfl|rfl|rfl <;> rfl
  obtain ⟨t,ran,state,frame⟩ := h.correct _ _ _ _ _ _ input oracle c s a x base
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl small ⟨rfl,rfl⟩
  refine ⟨t,ran,state,frame,?_⟩
  intro r late
  rcases frame.2.2.scalar r (by omega) with same | scalar
  · left
    rw [same]
    simp only [s,DualMix.initial,if_neg (show ¬r < 3 by omega)]
    split <;> first | rfl | omega
  exact .inr scalar

theorem released (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes decode t → t.Correct := by
  intro t read
  cases source.unique read
  obtain ⟨_,exec⟩ := decoded_execution source seen valid
  exact exec.correct

theorem refused {original : Inventory} {raw : CoreBytes.Bytes} {t : Shape}
    (old : CoreBytes.Projected raw decode t) (passed : Valid original.rows)
    (prior : Matches t original) (source : CoreBytes.Projected bytes decode q)
    (seen : Matches q v) (fail : ¬ Valid v.rows) :
    ¬ Valid v.rows ∧ bytes ≠ raw ∧ v.rows ≠ original.rows ∧ ¬ Matches q original := by
  have rows : v.rows ≠ original.rows := fun eq => fail (eq.symm ▸ passed)
  refine ⟨fail,?_,rows,fun h => rows (seen.raw.symm.trans h.raw)⟩
  intro eq
  subst raw
  cases source.unique old
  exact rows (seen.raw.symm.trans prior.raw)

namespace Controls

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [10,11,12]
  | 1 => row [20,21,22]
  | _ => row [30,31,32]

private def observe (grant : Bool) (y k d : Int) : Option (List Value × Nat) := do
  let (t,next) ← run (fun _ => grant) (initial input 3 42 (-2) 1 y k d) 7
  guard ((t 16).isNone && (t 17).isNone)
  return ([← t 0,← t 1,← t 2],next)

private def result (xs : List (List Int)) := some (xs.map (Value.array ∘ row),8)
private def unchanged := result [[10,11,12],[20,21,22],[30,31,32]]

theorem contents :
    observe true (-1) 2 2 = result [[10,21,12],[20,21,22],[30,42,32]] ∧
    observe false (-1) 2 2 = unchanged := ⟨rfl,rfl⟩

theorem faults :
    observe false (1-2^63) 2 (2^62) = none ∧
    observe false (2^63-1) 1 1 = none ∧
    observe false 0 (-1) 1 = none ∧
    observe false 0 0 0 = unchanged ∧
    observe true 0 0 0 = none ∧
    observe true 1 0 0 = none ∧
    observe true 4 0 0 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Makoto.S1.DualMix
