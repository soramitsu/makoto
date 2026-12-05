import audit.NativeProof.AffineAtom
import audit.NativeProof.DirectFormula
import audit.NativeProof.SchedulerGoal

namespace NativeProof.DirectAffineGoal
open ScalarNodes ScalarConstruction StructuralIntern DirectFormula

/-- A raw coefficient vector from checked integer lowering. -/
structure Leaf where
  c : Int
  a : List Int
  bounded : ∀ x ∈ c :: a, AffineAtom.inWord x

abbrev Table := SortTag → Nat → Option Leaf
abbrev State := Arena (List Int)
abbrev Premise := Term .prop × Nat

def read (table : Table) (tag : SortTag) (k : Nat) (s : State) : Option (State × Nat) := do
  let leaf ← table tag k
  return StructuralIntern.insert s (AffineAtom.request leaf.c leaf.a)

def atom (xs : List Int) (row : List Int) : Bool := decide (0 ≤ value (Prefix.rowOf row) xs)

def env (table : Table) (xs : List Int) (tag : SortTag) (k : Nat) : Bool :=
  match table tag k with
  | some l => atom xs (l.c :: l.a)
  | none => false

theorem read_value (table : Table) (xs : List Int) (tag : SortTag) (k : Nat)
    (s out : State) (i : Nat) (m : Nat → Bool) (wf : WellFormed s) (good : Good (atom xs) m s.nodes)
    (ok : read table tag k s = some (out,i)) : Result (atom xs) m s out i (env table xs tag k) := by
  cases h : table tag k with
  | none => simp [read,h] at ok
  | some leaf =>
    have ret : StructuralIntern.insert s (AffineAtom.request leaf.c leaf.a) = (out,i) := by
      simpa [read,h] using ok
    have ready : InRange s.nodes (AffineAtom.request leaf.c leaf.a) := by
      unfold AffineAtom.request
      split <;> simp [InRange, refs]
    have eqn : meaning (atom xs) m (AffineAtom.request leaf.c leaf.a) = atom xs (leaf.c::leaf.a) := by
      exact AffineAtom.request_meaning _ _ _ leaf.bounded m
    have wf' := (insert_add s wf _ ready).2.1
    have sem := insert_meaning s wf _ ready (atom xs) m good
    rw [eqn, ret] at sem
    exact ⟨by simpa only [ret] using wf', by simpa [env,h] using sem⟩

private theorem visit (table : Table) (xs : List Int) (e : Term tag) (s out : State) (i : Nat)
    (m : Nat → Bool) (wf : WellFormed s) (good : Good (atom xs) m s.nodes)
    (ok : DirectFormula.lower (read table) e s = some (out,i)) :
    Result (atom xs) m s out i (source (env table xs) e) :=
  lowered (atom xs) (env table xs) _ (fun _ => false) 0
    (fun t k s out id m wf good _ => read_value table xs t k s out id m wf good)
    e s out i m wf good ⟨Nat.zero_le _, fun j hj => by omega⟩ ok

def premises (table : Table) : List (Term .prop) → State → Option (State × List Premise)
  | [], s => some (s,[])
  | p :: ps, s => do
    let (mid,i) ← DirectFormula.lower (read table) p s
    let (out, rest) ← premises table ps mid
    return (out, (p,i) :: rest)

theorem visited (table : Table) (xs : List Int) (ps : List (Term .prop)) (s out : State)
    (roots : List Premise) (m : Nat → Bool) (wf : WellFormed s) (good : Good (atom xs) m s.nodes)
    (ok : premises table ps s = some (out,roots)) :
    roots.map Prod.fst = ps ∧ ∃ final, Good (atom xs) final out.nodes ∧
      Extends m final s.nodes.length out.nodes.length ∧
      ∀ t ∈ roots, final t.2 = source (env table xs) t.1 := by
  induction ps generalizing s out roots m with
  | nil =>
    cases ok
    exact ⟨rfl,m,good,⟨Nat.le_refl _,fun _ _ => rfl⟩,by simp⟩
  | cons p ps ih =>
    cases first : DirectFormula.lower (read table) p s with
    | none => simp [premises,first] at ok
    | some pair =>
      obtain ⟨mid,i⟩ := pair
      cases rest : premises table ps mid with
      | none => simp [premises,first,rest] at ok
      | some pair =>
        obtain ⟨last,more⟩ := pair
        obtain ⟨rfl,rfl⟩ : last = out ∧ (p,i)::more = roots := by simpa [premises,first,rest] using ok
        obtain ⟨wf',m',good',e₁,inRange,atId⟩ :=
          visit table xs p s mid i m wf good first
        obtain ⟨order,final,valid,e₂,allIds⟩ := ih mid last more m' wf' good' rest
        refine ⟨by simp [order],final,valid,⟨Nat.le_trans e₁.size e₂.size,?_⟩,?_⟩
        · intro n hn
          exact (e₂.old n (Nat.lt_of_lt_of_le hn e₁.size)).trans (e₁.old n hn)
        · intro t mem
          rcases List.mem_cons.mp mem with rfl | tl
          · exact (e₂.old i inRange).trans atId
          · exact allIds t tl

private theorem mapped_valid (xs : List Int) (m : Nat → Bool) (g : Graph (List Int))
    (h : valid (atom xs) m g) :
    valid (nonnegative xs) m (StructuralProjection.graphMap Prefix.rowOf g) := by
  intro i n hn
  simp only [StructuralProjection.graphMap,List.getElem?_map,Option.map_eq_some_iff] at hn
  obtain ⟨node,found,rfl⟩ := hn
  have hv := h i node found
  cases node <;> exact hv

def hypotheses (table : Table) (xs : List Int) (ps : List Premise) : List TranslateRoots.Hyp :=
  ps.map (fun (p,i) => (source (env table xs) p = true, .accepted i))

/-- Production carries the accepted premise IDs, independent of the values
used in the proof. The scheduler ignores the mathematical annotations. -/
def idsOnly (ps : List Premise) : List TranslateRoots.Hyp :=
  ps.map (fun (_,i) => (True, .accepted i))

private theorem erase (t : Table) (xs : List Int) (ps : List Premise) :
    TranslateRoots.collect (hypotheses t xs ps) = TranslateRoots.collect (idsOnly ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [hypotheses,idsOnly,List.map_cons,TranslateRoots.collect] at *
    rw [ih]

/-- The four audited checker functions as looked up by the interpreter. -/
structure Kernel where
  program : Nat → Option CoreExec.Fn
  entryId : Nat
  addId : Nat
  productId : Nat
  compareId : Nat
  entry : program entryId = some (Matrix.compiled addId productId compareId)
  adder : program addId = some Addition.compiled
  product : program productId = some (Product.compiled addId)
  cmp : program compareId = some Comparison.compiled

/-- Every emitted branch was passed with its selected weights to the actual
checker entry. A missing branch or false return cannot satisfy this premise. -/
def Accepted (k : Kernel) (width : Nat) (rows : Branches) : Prop :=
  ∀ b ∈ rows, ∃ (m : MatrixWire.Input) (ws : List Nat) (fuel : Nat),
    MatrixWire.columns m = width + 1 ∧
    MatrixWire.multipliers m = (MatrixTransport.picked (ws.zip b)).map Prod.fst ∧
    MatrixWire.cells m = MatrixTransport.flatten (MatrixWire.columns m) (MatrixTransport.picked (ws.zip b)) ∧
    CoreExec.observe k.program fuel k.entryId [.words (MatrixWire.cells m),
      .words (MatrixWire.multipliers m),.word (MatrixWire.columns m)] none = some (.flag true,none)

theorem accepted_refutes (k : Kernel) (xs : List Int) (rows : Branches)
    (ok : Accepted k xs.length rows) : TranslateRoots.Refutes xs rows :=
  TranslateRoots.matrix_refutes k.program k.entryId k.addId k.productId k.compareId
    k.entry k.adder k.product k.cmp xs rows ok

/-- Start with an empty graph. For Boolean combinations of supplied affine
tests, emit the claim and every premise in order. Refuting each emitted
matrix then proves the original formula on every assignment of the dense
input columns. The caller supplies neither a constructed graph nor a schedule. -/
theorem checked (table : Table) (claim : Term .prop) (ps : List (Term .prop))
    (width fuel : Nat) (storage : Row) (cols : List Nat) (order : cols.Perm (List.range' 1 width))
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints)
    (mid out : State) (i : Nat) (roots : List Premise) (rows : Branches)
    (first : DirectFormula.lower (read table) claim (empty _) = some (mid,i))
    (rest : premises table ps mid = some (out,roots))
    (hold : ∀ p ∈ ps, source (env table ((List.range' 1 width).map storage)) p = true)
    (done : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.nodes) (.accepted i)
      (idsOnly roots) [] cuts hints width fuel cols = .complete rows)
    (kernel : Kernel) (checkedRows : Accepted kernel cols.length rows) :
    source (env table ((List.range' 1 width).map storage)) claim = true := by
  let xs := (List.range' 1 width).map storage
  have good : Good (atom xs) (fun _ => false) (empty (List Int)).nodes :=
    ⟨by simp [empty,valid],by simp [empty],by simp⟩
  obtain ⟨wf,m,validMid,_,hi,meaningClaim⟩ := visit table xs claim _ mid i _ empty_good good first
  obtain ⟨allPs,final,validOut,ext,rootTruth⟩ := visited table xs ps mid out roots m wf validMid rest
  have sameRun : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.nodes) (.accepted i)
      (hypotheses table xs roots) [] cuts hints width fuel cols = .complete rows := by
    simpa only [Scheduler.lower, TranslateRoots.assemble, erase] using done
  refine Scheduler.checked_goal _ _ _ _ _ _ _ _ _ cols (fun _ => true) storage final rows
    (mapped_valid xs final out.nodes validOut.values) ?_ ?_ ?_ ?_ ?_ ?_ sameRun ?_
  · change final i = true ↔ source (env table xs) claim = true
    rw [ext.old _ hi,meaningClaim]
  · intro h member
    obtain ⟨⟨t,j⟩,hm,rfl⟩ := List.mem_map.mp member
    exact fun trueSource => (rootTruth (t,j) hm).trans trueSource
  · intro h member
    obtain ⟨⟨t,j⟩,hm,rfl⟩ := List.mem_map.mp member
    apply hold t
    rw [← allPs]
    exact List.mem_map.mpr ⟨(t,j),hm,rfl⟩
  · simp
  · rw [List.filter_eq_self.mpr (by intro _ _; rfl)]
    exact order
  · simp
  · apply accepted_refutes kernel
    simpa only [List.length_map] using checkedRows

end NativeProof.DirectAffineGoal
