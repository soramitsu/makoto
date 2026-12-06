import audit.NativeProof.MixedGraph
import audit.NativeProof.DirectEquality
import audit.NativeProof.MixedCompareSource

namespace NativeProof.MixedCompare
open ScalarDag ScalarNodes ScalarConstruction StructuralIntern AffineAtom
abbrev Arena := DirectEquality.Arena
abbrev graph := DirectEquality.graph

def relation : Op → Int → Int → Prop
  | .le, x,y => x ≤ y | .gt, x,y => x > y | .ge, x,y => x ≥ y
  | .lt, x,y => x < y | .eq, x,y => x = y | .ne, x,y => x ≠ y

def diff (a b : List Int) := zipChecked (fun x y => i128 (x-y)) a b

def geRows (s : Arena) (a b : List Int) : Option (Arena × Nat) := do
  let row ← diff a b
  match row with
  | [] => none
  | c::cs => return StructuralIntern.insert s (request c cs)

def baseRows : Base → Arena → List Int → List Int → Option (Arena × Nat)
  | .forward, s, a, b => geRows s a b
  | .reverse, s, a, b => geRows s b a
  | .equal, s, a, b => DirectEquality.eqRows s a b

/-- Both operands have already been visited. A strict relation appends its
negation only after the weak comparison or the equality conjunction. -/
def compareRows (op : Op) (s : Arena) (a b : List Int) : Option (Arena × Nat) := do
  let (out,i) ← baseRows (plan op).1 s a b
  return if (plan op).2 then StructuralIntern.insert out (.neg i) else (out,i)

def Meaning (xs : List Int) (m : Nat → Bool) (s out : Arena) (id : Nat) (p : Prop) : Prop :=
  WellFormed out ∧ ∃ next, Good (nonnegative xs) next (graph out) ∧
    Extends m next s.nodes.length out.nodes.length ∧ id < out.nodes.length ∧ (next id = true ↔ p)

private theorem ge_meaning {id : Nat} (s out : Arena) (wf : WellFormed s) (m : Nat → Bool)
    (xs a b : List Int) (good : Good (nonnegative xs) m (graph s)) (width : a.length = b.length)
    (ok : geRows s a b = some (out,id)) :
    Meaning xs m s out id (value (getRow a) xs ≥ value (getRow b) xs) := by
  cases result : diff a b with
  | none => simp [geRows,result] at ok
  | some row =>
    cases row with
    | nil => simp [geRows,result] at ok
    | cons c cs =>
      have equals : StructuralIntern.insert s (request c cs) = (out,id) := by simpa [geRows,result] using ok
      have ready : InRange s.nodes (request c cs) := by unfold request; split <;> simp [InRange,refs]
      have formed := (insert_add s wf _ ready).2.1
      have bounded := DirectEquality.zip_bounds (· - ·) a b (c::cs) width result
      have built := nonnegative_build s wf c cs xs bounded
      dsimp only at built
      rw [equals] at formed built
      obtain ⟨next,g,n,idx,truth⟩ := constructed built good
      have difference : getRow (c::cs) = minus (getRow a) (getRow b) := by
        have h := checked_combine a b (c::cs) (· - ·) (by rfl) width result
        ext k
        simpa [minus,plus,times,Int.sub_eq_add_neg] using congrFun h k
      refine ⟨formed,next,g,by simpa [graph,DirectEquality.graph] using n,
        by simpa [graph,DirectEquality.graph] using idx,?_⟩
      rw [truth]
      change decide (0 ≤ value (getRow (c::cs)) xs) = true ↔ _
      rw [difference,val_minus,decide_eq_true_eq]
      omega

private theorem negate (xs : List Int) (m : Nat → Bool) (s mid : Arena) (i : Nat) (p : Prop)
    (ok : Meaning xs m s mid i p) :
    Meaning xs m s (StructuralIntern.insert mid (.neg i)).1 (StructuralIntern.insert mid (.neg i)).2 (¬p) := by
  obtain ⟨formed,cur,g,ext,valid,truth⟩ := ok
  have ready : InRange mid.nodes (Node.neg i) := by simpa [InRange, refs] using valid
  have step := finite_row_add mid formed _ ready
  obtain ⟨next, g',ext',valid',val⟩ := add_sound g step
  have n : mid.nodes.length ≤ (StructuralIntern.insert mid (.neg i)).1.nodes.length := by simpa using ext'.size
  refine ⟨(insert_add mid formed _ ready).2.1, next, g', ⟨Nat.le_trans ext.size n,?_⟩, by simpa using valid',?_⟩
  · intro j hj
    exact (ext'.old j (by simpa using Nat.lt_of_lt_of_le hj ext.size)).trans (ext.old j hj)
  · change next _ = !(cur i) at val
    rw [val]
    cases h : cur i <;> simpa [h] using not_congr truth

def baseRelation : Base → Int → Int → Prop
  | .forward, x,y => x ≥ y | .reverse, x,y => x ≤ y | .equal, x,y => x = y

private theorem dispatch_truth (op : Op) (x y : Int) :
    relation op x y ↔
      if (plan op).2 then ¬baseRelation (plan op).1 x y else baseRelation (plan op).1 x y := by
  cases op <;> simp [relation,plan,baseRelation] <;> omega

/-- For every successful signed comparison, the returned ID has the source
truth under an extension of the initial assignment. Every existing ID
retains its previous value, including shared atoms and simplified roots. -/
theorem rows_meaning (op : Op) {id : Nat} (s out : Arena) (wf : WellFormed s) (m : Nat → Bool)
    (xs a b : List Int) (good : Good (nonnegative xs) m (graph s)) (width : a.length = b.length)
    (ok : compareRows op s a b = some (out,id)) :
    Meaning xs m s out id (relation op (value (getRow a) xs) (value (getRow b) xs)) := by
  cases compiled : baseRows (plan op).1 s a b with
  | none => simp [compareRows,compiled] at ok
  | some stage =>
    obtain ⟨mid,i⟩ := stage
    have known : Meaning xs m s mid i (baseRelation (plan op).1 (value (getRow a) xs) (value (getRow b) xs)) := by
      cases sel : (plan op).1 <;> rw [sel] at compiled
      case forward => exact ge_meaning s mid wf m xs a b good width compiled
      case reverse => exact ge_meaning s mid wf m xs b a good width.symm compiled
      case equal => exact DirectEquality.rows_meaning s mid wf m xs a b good width compiled
    have ret : (if (plan op).2 then StructuralIntern.insert mid (.neg i) else (mid,i)) = (out,id) := by
      simpa only [compareRows,compiled,bind,Option.bind_some,pure,Option.pure_def,Option.some.injEq] using ok
    rw [propext (dispatch_truth op _ _)]
    split at ret
    next yes =>
      have n := negate xs m s mid i _ known
      rw [ret] at n
      simpa [yes] using n
    next no =>
      cases ret
      simpa [no] using known

/-- A failed checked subtraction never manufactures a graph root. -/
theorem diff_failure (op : Op) (s : Arena) (a b : List Int)
    (fail : (match (plan op).1 with | .reverse => diff b a | _ => diff a b) = none) :
    compareRows op s a b = none := by
  cases op <;> simp [plan] at fail ⊢ <;>
    simp [compareRows,plan,baseRows,geRows,DirectEquality.eqRows,DirectEqualitySource.subtractRight,diff] at fail ⊢ <;>
    simp [fail]

theorem negation_failure (s : Arena) (a b row : List Int) (difference : diff a b = some row)
    (fail : mapChecked (fun x => i128 (x * (-1))) row = none) :
    compareRows .eq s a b = none ∧ compareRows .ne s a b = none := by
  have failed : DirectEquality.eqRows s a b = none := by
    unfold DirectEquality.eqRows
    change (do
      let d ← diff a b
      let n ← mapChecked (fun x => i128 (x * (-1))) d
      _) = none
    simp only [difference,bind,Option.bind_some,fail,Option.bind_none]
  simp [compareRows,plan,baseRows,failed]

def Step (s : Arena) (result : Arena × Nat) :=
  WellFormed result.1 ∧ MixedGraph.Retains s.nodes result.1.nodes ∧ result.2 < result.1.nodes.length

private theorem insert_step (s : Arena) (wf : WellFormed s) (node : Node (List Int))
    (ready : InRange s.nodes node) : Step s (StructuralIntern.insert s node) := by
  obtain ⟨added,well,keep,_⟩ := insert_add s wf node ready
  refine ⟨well,keep,?_⟩
  generalize eqn : StructuralIntern.insert s node = result at *
  rcases result with ⟨last,id⟩
  have bound {g out : Graph (List Int)} {choice : Choice (List Int)} {idx : Nat} (h : Store g choice out idx) :
      idx < out.length := by
    cases h with
    | keep hi => exact hi
    | hit found => exact (List.getElem?_eq_some_iff.mp found).choose
    | fresh => simp
  exact bound added

private theorem atom_step (s : Arena) (wf : WellFormed s) (c : Int) (cs : List Int) :
    Step s (StructuralIntern.insert s (request c cs)) := by
  apply insert_step _ wf
  unfold request
  split <;> simp [InRange,refs]

private theorem pair_step (s : Arena) (wf : WellFormed s) (c d : Int) (cs ds : List Int) :
    let a := StructuralIntern.insert s (request c cs)
    let b := StructuralIntern.insert a.1 (request d ds)
    Step s (StructuralIntern.insert b.1 (DirectEquality.pairNode a.2 b.2)) := by
  dsimp only
  obtain ⟨wa,ka,ia⟩ := atom_step s wf c cs
  obtain ⟨wb,kb,ib⟩ := atom_step _ wa d ds
  have ready : InRange (StructuralIntern.insert (StructuralIntern.insert s (request c cs)).1 (request d ds)).1.nodes (DirectEquality.pairNode (StructuralIntern.insert s (request c cs)).2
      (StructuralIntern.insert (StructuralIntern.insert s (request c cs)).1 (request d ds)).2) := by
    intro k mem
    rcases (show k = _ ∨ k = _ by simpa [refs, DirectEquality.pairNode,DirectEqualitySource.bothSigns] using mem) with rfl|rfl
    · exact kb.range _ ia
    · exact ib
  obtain ⟨wc,kc,ic⟩ := insert_step _ wb _ ready
  exact ⟨wc,(ka.trans kb).trans kc,ic⟩

private theorem ge_step (s : Arena) (wf : WellFormed s) (a b : List Int) (out : Arena × Nat)
    (ok : geRows s a b = some out) : Step s out := by
  cases h : diff a b with
  | none => simp [geRows,h] at ok
  | some l =>
    cases l with
    | nil => simp [geRows,h] at ok
    | cons c cs =>
      have eqn : StructuralIntern.insert s (request c cs) = out := by simpa [geRows,h] using ok
      exact eqn ▸ atom_step s wf c cs

private theorem eq_step (s : Arena) (wf : WellFormed s) (a b : List Int) (out : Arena × Nat)
    (ok : DirectEquality.eqRows s a b = some out) : Step s out := by
  simp only [DirectEquality.eqRows,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,_,n,_,last⟩ := ok
  cases d with
  | nil => contradiction
  | cons c cs =>
    cases n with
    | nil => contradiction
    | cons z zs => exact (Option.some.inj last) ▸ pair_step s wf c z cs zs

theorem shape (op : Op) (s out : Arena) (id : Nat) (a b : List Int) (wf : WellFormed s)
    (ok : compareRows op s a b = some (out,id)) :
    WellFormed out ∧ MixedGraph.Retains s.nodes out.nodes ∧ id < out.nodes.length := by
  cases base : baseRows (plan op).1 s a b with
  | none => simp [compareRows,base] at ok
  | some p =>
    obtain ⟨mid,i⟩ := p
    have done : Step s (mid,i) := by
      cases sel : (plan op).1 <;> rw [sel] at base
      case equal => exact eq_step _ wf _ _ _ base
      case forward | reverse => exact ge_step _ wf _ _ _ base
    obtain ⟨well,keep,inRange⟩ := done
    have ret : (if (plan op).2 then StructuralIntern.insert mid (.neg i) else (mid,i)) = (out,id) := by
      simpa only [compareRows,base,bind,Option.bind_some,pure,Option.pure_def,Option.some.injEq] using ok
    split at ret
    · have step := insert_step mid well (.neg i) (by simpa [InRange,refs] using inRange)
      rw [ret] at step
      exact ⟨step.1,keep.trans step.2.1,step.2.2⟩
    · cases ret; exact ⟨well,keep,inRange⟩

private theorem mapped_backward (s : Arena) (wf : WellFormed s) : Backward (graph s) := by
  intro i n found j mem
  simp only [graph,DirectEquality.graph,StructuralProjection.graphMap,List.getElem?_map,
    Option.map_eq_some_iff] at found
  obtain ⟨original,atNode,rfl⟩ := found
  exact wf.backwards _ _ atNode _ (by simpa only [StructuralProjection.refs_map] using mem)

/-- State-independent truth at the returned gate. The final valuation can
be supplied after further binder allocations and earlier nodes keep their
structural IDs. -/
theorem final_value (op : Op) (s out : Arena) (id : Nat) (wf : WellFormed s)
    (xs a b : List Int) (width : a.length = b.length)
    (ok : compareRows op s a b = some (out,id)) (m : Nat → Bool)
    (valid : ScalarNodes.valid (nonnegative xs ∘ Prefix.rowOf) m out.nodes) :
    m id = true ↔ relation op (value (getRow a) xs) (value (getRow b) xs) := by
  obtain ⟨formed,keep,bound⟩ := shape op s out id a b wf ok
  have initial := MixedGraph.project_valid Prefix.rowOf (nonnegative xs) (keep.truth valid)
  have good := MixedGraph.masked_good (mapped_backward s wf) _ m initial
  obtain ⟨_,next,validNext,_,_,atId⟩ := rows_meaning op s out wf _ xs a b good width ok
  have projected := MixedGraph.project_valid Prefix.rowOf (nonnegative xs) valid
  have same := MixedGraph.unique_values (mapped_backward out formed) (nonnegative xs) m next
    projected validNext.values id (by simpa [graph,DirectEquality.graph] using bound)
  rwa [same]

end NativeProof.MixedCompare
