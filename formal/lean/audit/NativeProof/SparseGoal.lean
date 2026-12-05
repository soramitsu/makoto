import audit.NativeProof.DirectAffineGoal
import audit.NativeProof.SparseGoalColumns

namespace NativeProof.SparseGoal
open BinderRead BinderTrace ScalarNodes ScalarConstruction StructuralIntern
open DirectFormula DirectAffineGoal TranslateRoots StorageColumns

abbrev Input := DirectFormula.Term .prop

/-- The requests performed by the term visitor precede its classified return.
An unsupported suffix can thus leave a list column, length root or gate. -/
inductive Outcome where
  | supported (term : Input) (root : Nat)
  | omitted (original : List Int → Prop)
  | invalid

structure Visit where
  requests : List Request
  outcome : Outcome

def effects : List Visit → Option (List Request)
  | [] => some []
  | v :: rest => match v.outcome with
    | .invalid => none
    | _ => (effects rest).map (v.requests ++ ·)

theorem effects_order (ps : List Visit) (rs : List Request) (ok : effects ps = some rs) :
    rs = ps.flatMap Visit.requests := by
  induction ps generalizing rs with
  | nil => cases ok; rfl
  | cons v tail ih =>
    cases y : v.outcome <;> simp [effects,y] at ok
    all_goals obtain ⟨a,h,rfl⟩ := ok; simp [ih _ h]

theorem invalid_refused (ps : List Visit) (bad : ∃ v ∈ ps, v.outcome = .invalid) : effects ps = none := by
  induction ps with
  | nil => simp at bad
  | cons v tail ih =>
    obtain ⟨u,mem,invalid⟩ := bad
    rcases List.mem_cons.mp mem with rfl|rest
    · simp [effects,invalid]
    · have nothing := ih ⟨u,rest,invalid⟩
      cases h : v.outcome <;> simp [effects,h,nothing]

def classified (table : Table) (xs : List Int) (o : Outcome) : Hyp := match o with
  | .supported e i => (source (env table xs) e = true,.accepted i)
  | .omitted p => (p xs,.unsupported)
  | .invalid => (False,.failed)

def ids (o : Outcome) : Hyp := (True, match o with
  | .supported _ i => .accepted i | .omitted _ => .unsupported | .invalid => .failed)

theorem same_collection (table : Table) (xs : List Int) (ps : List Visit) :
    collect (ps.map (fun v => classified table xs v.outcome)) = collect (ps.map (fun v => ids v.outcome)) := by
  induction ps with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons]
    cases h : v.outcome with
    | supported e i => exact congrArg (Option.map ((i,TranslateRootsSource.hypPositive)::·)) ih
    | omitted p => exact ih
    | invalid => rfl

/-- Independent lookup of the returned affine/Boolean root, including
constant-folded and shared subterms. Only IDs already in the observed arena
can justify an accepted return. -/
def rootOK (s : BinderRead.State) (table : Table) (e : Input) (i : Nat) : Bool :=
  match DirectFormula.lower (DirectAffineGoal.read table) e s.arena with
  | some (_, j) => i == j && i < s.arena.nodes.length
  | none => false

def returned (s : BinderRead.State) (table : Table) : Outcome → Bool
  | .supported e i => rootOK s table e i
  | .omitted _ => true
  | .invalid => false

private theorem root_value (s : BinderRead.State) (table : Table) (e : Input) (i : Nat) (xs : List Int)
    (wf : WellFormed s.arena) (good : Good (atom xs) m s.arena.nodes) (seen : rootOK s table e i = true) :
    m i = source (env table xs) e := by
  cases visited : DirectFormula.lower (DirectAffineGoal.read table) e s.arena with
  | none => simp [rootOK,visited] at seen
  | some result =>
    obtain ⟨out,j⟩ := result
    obtain ⟨rfl, inside⟩ := (show i = j ∧ i < s.arena.nodes.length by simpa [rootOK,visited] using seen)
    obtain ⟨_,next,_,older,_,atRoot⟩ := DirectFormula.lowered (atom xs) (env table xs) _
      (fun _ => false) 0 (fun t k s o j m wf good _ => read_value table xs t k s o j m wf good)
      e _ _ _ _ wf good ⟨Nat.zero_le _, by intro k h; omega⟩ visited
    exact (older.old _ inside).symm.trans atRoot

/-- Restrict the jointly realized valuation to allocated IDs. Every port is
backward, so this still realizes the binder and formula graph. -/
private theorem bounded_model (xs : List Int) (g : Graph (List Int)) (prior : Nat → Bool)
    (back : Backward g) (validBefore : valid (atom xs) prior g) :
    ∃ m, Good (atom xs) m g := by
  let m := fun i => if i < g.length then prior i else false
  refine ⟨m, ?_, fun i node found j mem => Nat.lt_trans (back i node found j mem)
    (List.getElem?_eq_some_iff.mp found).choose, fun i out => if_neg (by omega)⟩
  intro i q found
  have within := (List.getElem?_eq_some_iff.mp found).choose
  have same : ∀ j ∈ refs q, m j = prior j := fun j h => if_pos (Nat.lt_trans (back i q found j h) within)
  have eq : meaning (atom xs) m q = meaning (atom xs) prior q := by
    cases q <;> simp_all [meaning,refs]
  exact (show m i = prior i from if_pos within).trans ((validBefore i q found).trans eq.symm)

/-- The source lengths used to justify the positive IDs have already been
proved by the binder trace. The scheduler never reads the second component. -/
def lengthRoots (s : BinderRead.State) := s.lengths.map (fun i => (i,(0 : Nat)))

def start (n cap : Nat) (bound : TracedSequenceEquality.Decls) (claimEffects : List Request)
    (ps : List Visit) : Option BinderRead.State := do
  let rs ← effects ps
  run bound cap (initial n cap) (claimEffects ++ rs)

/-- Accepted observed goal, with the column order and length roots from the
same state's cache. Rechecking support here is optional audit work on graph
atoms; the scheduler derives the support of every emitted matrix row. -/
theorem checked (n cap : Nat) (rho : Nat → BinderRead.Source α) (bound : TracedSequenceEquality.Decls)
    (decl : Declarations bound n rho) (table : Table) (claim : Input) (claimId : Nat)
    (claimEffects : List Request) (ps : List Visit) (s : BinderRead.State) (free : Nat → Int)
    (ran : start n cap bound claimEffects ps = some s)
    (claimOK : rootOK s table claim claimId = true) (allOK : ps.all (fun v => returned s table v.outcome) = true)
    (holds : ∀ v ∈ ps, (classified table (words s rho (TracedSequenceEquality.padding n cap s free)) v.outcome).1)
    (graphOK : supported s.used.length s.arena.nodes = true)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) (rows : Branches)
    (done : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf s.arena.nodes) (.accepted claimId)
      (ps.map (fun v => ids v.outcome)) (lengthRoots s) cuts hints (min n cap) fuel
      (projectedColumns s) = .complete rows)
    (k : Kernel) (accepted : Accepted k (projectedColumns s).length rows) :
    source (env table (words s rho (TracedSequenceEquality.padding n cap s free))) claim = true := by
  simp only [start,bind,Option.bind_eq_some_iff] at ran
  obtain ⟨rest,_,all⟩ := ran
  let tail := TracedSequenceEquality.padding n cap s free
  let xs := words s rho tail
  have inv := BinderTrace.from_empty _ n cap rho bound decl all
  obtain ⟨initialM,initialTruth,_,_⟩ := realized _ n cap rho bound decl all tail
  obtain ⟨m,good⟩ := bounded_model xs _ initialM inv.arena.backwards initialTruth
  have size : xs.length = min n cap := by
    have space := inv.bound_count
    simp only [xs,tail,words,TracedSequenceEquality.padding,List.length_append,List.length_map,List.length_range]
    omega
  have back : (List.range' 1 (min n cap)).map (storage xs) = xs := size ▸ original_columns xs
  let hs := ps.map (fun v => classified table xs v.outcome)
  have sameRun : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf s.arena.nodes) (.accepted claimId) hs (lengthRoots s) cuts hints (min n cap) fuel
      (projectedColumns s) = .complete rows := by
    simpa only [Scheduler.lower, assemble,hs,same_collection] using done
  have validFinal : valid (nonnegative xs) m (StructuralProjection.graphMap Prefix.rowOf s.arena.nodes) := by
    intro i q found
    simp only [StructuralProjection.graphMap,List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨primitive,atId,rfl⟩ := found
    have val := good.values i primitive atId
    cases primitive <;> exact val
  apply Scheduler.checked_goal _ (.accepted claimId) _ hs (lengthRoots s) cuts hints (min n cap) fuel
    (projectedColumns s) (kept s.used.length) (storage xs) m rows
  · simpa only [back] using validFinal
  · change m claimId = true ↔ source (env table xs) claim = true
    rw [root_value s table claim claimId xs inv.arena good claimOK]
  · intro h mem
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp mem
    cases ret : v.outcome <;> simp [classified,HypMeans]
    case supported e i =>
      exact fun yes => (root_value s table e i xs inv.arena good (by simpa [ret,returned] using
        (List.all_eq_true.mp allOK v vm))).trans yes
  · intro h mem
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp mem
    exact holds _ vm
  · intro l mem
    obtain ⟨i,seen,rfl⟩ := List.mem_map.mp mem
    exact inv.lengths i seen tail m good.values
  · exact slot_order s _ inv.bound_count
  · intro roots raw _ expansion
    exact StorageColumns.omitted_coefficients raw _ _ (Scheduler.all_emitted _ _ _ _ _ _
      (graph_rows _ _ graphOK) _ expansion)
  · exact sameRun
  · exact accepted_refutes k _ _ (by simpa using accepted)

end NativeProof.SparseGoal
