import ResidualPublicationEntry
import ResidualPublicationRows

/-!
Carry the actual instruction log across backedges. The initial memory
suffices for every read because all backedges have an empty log. A shape
failure has an empty log too, including failures before the prologue.
-/
namespace NiuePay.A64.Residual.Publication
open NiuePay.Batch Adaptive Bytes
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem rowTrace (h : Head) (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    row h n s d i r = (Physical.addressed.row h n s d i r).map Stores.rowLog := by
  cases h
  · exact checkedTrace n s d i r
  · exact regularTrace n s d i r
  · exact mixedTrace n s d i r

def walk (n : Lengths) (s : Totals) (load : Nat → Option Row) :
    Nat → Stores.Result → Option (Outcome Totals × Stores.Log)
  | _, none => none
  | _, some (.done out, log) => some (out, log)
  | 0, some (.loop .., _) => none
  | fuel+1, some (.loop h i d, log) =>
    match load i.toNat with
    | none => none
    | some r =>
      let next := (row h n s d i r).map fun (cut, stores) => (cut, log ++ stores)
      walk n s load fuel next

private theorem rowWalk (n : Lengths) (s : Totals) (load : Nat → Option Row)
    (fuel : Nat) (t : Option Stop) :
    walk n s load fuel (t.map Stores.rowLog) =
      (Adaptive.walk Physical.addressed n s load fuel t).map fun out =>
        (out, Stores.image out.totals) := by
  induction fuel generalizing t with
  | zero =>
    cases t with
    | none => rfl
    | some cut => cases cut <;> rfl
  | succ k ih =>
    cases t with
    | none => rfl
    | some cut =>
      cases cut with
      | done => rfl
      | loop h i d =>
        cases rd : load i.toNat with
        | none => simp only [Option.map_some, Stores.rowLog, walk, Adaptive.walk, rd]; rfl
        | some r =>
          simp only [Option.map_some, Stores.rowLog, walk, Adaptive.walk, rd, rowTrace,
            List.nil_append]
          rw [Option.map_map]
          exact ih (Physical.addressed.row h n s d i r)

theorem trace (n : Lengths) (s : Totals) (load : Nat → Option Row) (changes : Word) :
    walk n s load n.kind.toNat (enter n s changes) =
      (Adaptive.walk Physical.addressed n s load n.kind.toNat (Physical.enter n s changes)).map
        fun out => (out, if n.valid then Stores.image out.totals else []) := by
  rw [entryTrace]
  by_cases valid : n.valid
  · have same : (Physical.enter n s changes).map Stores.entryLog =
        (Physical.enter n s changes).map Stores.rowLog := by
      rw [Physical.entry, entryEq, Deferred.entrySpec, if_pos valid]
      split
      · rfl
      · split <;> rfl
    simp only [same, if_pos valid]
    exact rowWalk _ _ _ _ _
  · simp only [Physical.entry, entryEq, Deferred.entrySpec, if_neg valid, tag,
      Option.map_some, Stores.entryLog, if_true, walk, Adaptive.walk]

def run (n : Lengths) (s : Totals) (m : Memory) (b : Bases) :
    Option (Outcome Totals × Stores.Log) := do
  let x8 ← Execution.sample n m b
  walk n s (read m b) n.kind.toNat (enter n s x8)

theorem runTrace (n : Lengths) (s : Totals) (m : Memory) (b : Bases) :
    run n s m b = (Execution.run Physical.addressed n s m b).map fun out =>
      (out, if n.valid then Stores.image out.totals else []) := by
  unfold run Execution.run
  cases Execution.sample n m b with
  | none => rfl
  | some x8 => exact trace n s (read m b) x8

#print axioms rowTrace
#print axioms trace
#print axioms runTrace
end NiuePay.A64.Residual.Publication
