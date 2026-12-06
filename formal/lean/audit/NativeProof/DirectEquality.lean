import audit.NativeProof.AffineAtom
import audit.NativeProof.DirectSequence
import audit.NativeProof.DirectEqualitySource

namespace NativeProof.DirectEquality
open ScalarDag ScalarNodes ScalarConstruction StructuralIntern AffineAtom DirectEqualitySource

abbrev Arena := StructuralIntern.Arena (List Int)
abbrev graph (s : Arena) := StructuralProjection.graphMap Prefix.rowOf s.nodes

def pairNode (i j : Nat) : Node (List Int) :=
  .binary (if bothSigns then .conj else .disj) i j

/-- This is the Eq arm's actual allocation order, including any cache hits
or simplified conjunction. Arithmetic failure occurs before the first insert. -/
def eqRows (s : Arena) (a b : List Int) : Option (Arena × Nat) := do
  let diff ← zipChecked (fun x y => i128 (if subtractRight then x-y else x+y)) a b
  let neg ← mapChecked (fun x => i128 (x * (if reverseSign then -1 else 1))) diff
  match diff, neg with
  | c::cs, d::ds =>
    let (first, i) := insert s (request c cs)
    let (second, j) := insert first (request d ds)
    return insert second (pairNode i j)
  | _, _ => none

private theorem word_ok (z v : Int) (ok : i128 z = some v) : inWord v := by
  unfold i128 at ok
  split at ok
  next bounded => cases ok; exact bounded
  next => contradiction

theorem zip_bounds (op : Int → Int → Int) (a b out : List Int)
    (width : a.length = b.length)
    (ok : zipChecked (fun x y => i128 (op x y)) a b = some out) : ∀ x ∈ out, inWord x := by
  induction a generalizing b out with
  | nil => cases ok; simp
  | cons x a ih =>
    cases b with
    | nil => simp at width
    | cons y b =>
      simp only [zipChecked, bind, Option.bind_eq_some_iff] at ok
      obtain ⟨v, fits, tail, built, eq⟩ := ok
      cases eq
      exact List.forall_mem_cons.mpr ⟨word_ok _ _ fits, ih b tail (by simpa using width) built⟩

private theorem map_bounds (op : Int → Int) (a out : List Int)
    (ok : mapChecked (fun x => i128 (op x)) a = some out) : ∀ x ∈ out, inWord x := by
  induction a generalizing out with
  | nil => cases ok; simp
  | cons x a ih =>
    simp only [mapChecked,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,fits,tail,built,eq⟩ := ok
    cases eq
    exact List.forall_mem_cons.mpr ⟨word_ok _ _ fits, ih tail built⟩

private theorem store_bounds {g out : Graph A} {c : Choice A} (h : Store g c out i) :
    g.length ≤ out.length ∧ i < out.length := by
  cases h with
  | keep hi => exact ⟨Nat.le_refl _,hi⟩
  | hit eq => exact ⟨Nat.le_refl _, (List.getElem?_eq_some_iff.mp eq).choose⟩
  | fresh => simp

private theorem ready_atom (s : Arena) (c : Int) (cs : List Int) : InRange s.nodes (request c cs) := by
  unfold request
  split <;> simp [InRange,refs]

/-- The three insertions supply the entire Build trace for the two original
signed inequalities, including normalized leaves and a simplified parent. -/
theorem pair_build (s : Arena) (wf : WellFormed s)
    (c d : Int) (cs ds xs : List Int)
    (bc : ∀ v ∈ c::cs, inWord v) (bd : ∀ v ∈ d::ds, inWord v) :
    let a := insert s (request c cs)
    let b := insert a.1 (request d ds)
    let f := insert b.1 (pairNode a.2 b.2)
    WellFormed f.1 ∧ Build (nonnegative xs)
      (.binary .conj (.atom (Prefix.rowOf (c::cs))) (.atom (Prefix.rowOf (d::ds)))) (graph s) (graph f.1) f.2 := by
  dsimp only
  have first := insert_add s wf _ (ready_atom s c cs)
  have second := insert_add _ first.2.1 _ (ready_atom _ d ds)
  have i := (store_bounds first.1).2
  have j := store_bounds second.1
  have later := Nat.lt_of_lt_of_le i j.1
  have ready : InRange (insert (insert s (request c cs)).1 (request d ds)).1.nodes (pairNode (insert s (request c cs)).2
      (insert (insert s (request c cs)).1 (request d ds)).2) := by
    intro k member
    rcases (show k = _ ∨ k = _ by simpa [pairNode,refs,bothSigns] using member) with rfl | rfl
    · exact later
    · exact j.2
  refine ⟨(insert_add _ second.2.1 _ ready).2.1, .binary
    (nonnegative_build s wf c cs xs bc) (nonnegative_build _ first.2.1 d ds xs bd) ?_⟩
  exact finite_row_add _ second.2.1 _ ready

/-- Acceptance for an arbitrary well-formed prefix extends its original
valuation and gives both directions of source equality at the returned ID. -/
theorem rows_meaning {id : Nat} (s out : Arena) (wf : WellFormed s) (m : Nat → Bool) (xs a b : List Int)
    (good : Good (nonnegative xs) m (graph s)) (width : a.length = b.length)
    (ok : eqRows s a b = some (out, id)) :
    WellFormed out ∧ ∃ next, Good (nonnegative xs) next (graph out) ∧
      Extends m next s.nodes.length out.nodes.length ∧ id < out.nodes.length ∧
      (next id = true ↔ value (getRow a) xs = value (getRow b) xs) := by
  simp only [eqRows, bind, Option.bind_eq_some_iff,subtractRight,reverseSign,↓reduceIte] at ok
  obtain ⟨diff,hd,neg,hn,endAt⟩ := ok
  cases diff with
  | nil => contradiction
  | cons c cs =>
    cases neg with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨post,built⟩ := pair_build s wf c d cs ds xs (zip_bounds _ _ _ _ width hd)
        (map_bounds _ _ _ hn)
      let first := insert s (request c cs)
      let second := insert first.1 (request d ds)
      let last := insert second.1 (pairNode first.2 second.2)
      have lastEq : last = (out,id) := Option.some.inj endAt
      change WellFormed last.1 at post
      change Build _ _ _ (graph last.1) last.2 at built
      rw [lastEq] at post built
      obtain ⟨next,gn,extended,valid,truthAt⟩ := constructed built good
      refine ⟨post, next, gn, by simpa [graph] using extended, by simpa [graph] using valid, ?_⟩
      have diffRow : getRow (c::cs) = minus (getRow a) (getRow b) := by
        have h := checked_combine a b (c::cs) (· - ·) (by rfl) width hd
        ext k
        simpa [minus,plus,times,Int.sub_eq_add_neg] using congrFun h k
      have negRow := checked_scale (c::cs) (d::ds) (-1) hn
      rw [truthAt]
      change (decide (0 ≤ value (getRow (c::cs)) xs) && decide (0 ≤ value (getRow (d::ds)) xs)) = true ↔ _
      rw [negRow, diffRow, val_times, val_minus]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega

theorem sequence_equality {id : Nat} (s out : Arena) (wf : WellFormed s) (m : Nat → Bool) (xs : List Int)
    (good : Good (nonnegative xs) m (graph s))
    (src : Nat → DirectSequence.Lists α) (env : Nat → Option DirectSequence.Cells)
    (agree : ∀ k r, env k = some r → DirectSequence.Represents xs.length xs (src k) r)
    (a b : DirectSequence.Expr α) (left right : DirectSequence.Cells)
    (l : DirectSequence.lowerSeq xs.length env a = some left)
    (r : DirectSequence.lowerSeq xs.length env b = some right)
    (ok : eqRows s left.2 right.2 = some (out,id))
    (equal : (DirectSequence.source src a).2 = (DirectSequence.source src b).2) :
    WellFormed out ∧ ∃ next, Good (nonnegative xs) next (graph out) ∧
      Extends m next s.nodes.length out.nodes.length ∧ id < out.nodes.length ∧ next id = true := by
  obtain ⟨_,lw,lv⟩ := DirectSequence.sequence _ _ _ _ agree _ _ l
  obtain ⟨_,rw,rv⟩ := DirectSequence.sequence _ _ _ _ agree _ _ r
  obtain ⟨post,next,g,e,i,truth⟩ := rows_meaning s out wf m xs _ _ good (lw.trans rw.symm) ok
  exact ⟨post,next,g,e,i,truth.mpr (by rw [lv,rv,equal])⟩

/-- Compose the two source sequence visits, the same-carrier check, and
the actual finite-row equality instructions for a whole positive premise. -/
def lowerPremise (n : Nat) (s : Arena) (env : Nat → Option DirectSequence.Cells)
    (left right : DirectSequence.Expr α) : Option (Arena × Nat) := do
  let a ← DirectSequence.lowerSeq n env left
  let b ← DirectSequence.lowerSeq n env right
  if a.1 != b.1 then none else eqRows s a.2 b.2

theorem from_empty {id : Nat} (out : Arena) (xs : List Int)
    (src : Nat → DirectSequence.Lists α) (env : Nat → Option DirectSequence.Cells)
    (agree : ∀ k r, env k = some r → DirectSequence.Represents xs.length xs (src k) r)
    (a b : DirectSequence.Expr α)
    (done : lowerPremise xs.length (empty _) env a b = some (out,id))
    (equal : (DirectSequence.source src a).2 = (DirectSequence.source src b).2) :
    WellFormed out ∧ ∃ m, Good (nonnegative xs) m (graph out) ∧ id < out.nodes.length ∧ m id = true := by
  simp only [lowerPremise, bind, Option.bind_eq_some_iff] at done
  obtain ⟨left,l,right,r,selected⟩ := done
  split at selected
  · contradiction
  · have initial : Good (nonnegative xs) (fun _ => false) (graph (empty _)) := by
      exact ⟨by simp [graph,empty,StructuralProjection.graphMap,ScalarNodes.valid],
        by simp [graph,empty,StructuralProjection.graphMap], by simp⟩
    obtain ⟨final,m,valid,_,index,holds⟩ :=
      sequence_equality _ _ (StructuralIntern.empty_good (A := List Int)) _ xs initial src env agree a b left right l r selected equal
    exact ⟨final,m,valid,index,holds⟩

end NativeProof.DirectEquality
