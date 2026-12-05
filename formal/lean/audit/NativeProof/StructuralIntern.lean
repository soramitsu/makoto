import audit.NativeProof.StructuralCache
import audit.NativeProof.StructuralProjection

namespace NativeProof.StructuralIntern
open ScalarNodes ScalarConstruction StructuralInternSource

def InRange (g : Graph A) (node : Node A) := ∀ j ∈ refs node, j < g.length
def ValidChoice (g : Graph A) : Choice A → Prop
  | .keep i => i < g.length
  | .node n => InRange g n

private theorem getBound (g : Graph A) (back : Backward g) (i : Nat) :
    InRange g (ScalarConstruction.get g i) := by
  cases atId : g[i]? with
  | none => simp [ScalarConstruction.get,atId,InRange,refs]
  | some n =>
    have h := (List.getElem?_eq_some_iff.mp atId).choose
    intro j mem
    have hj := back i n atId j (by simpa [ScalarConstruction.get,atId] using mem)
    omega

private theorem negBound (g : Graph A) (back : Backward g) (i : Nat) (hi : i < g.length) :
    ValidChoice g (negate (ScalarConstruction.get g) i) := by
  have safe := getBound g back i
  cases n : ScalarConstruction.get g i <;> simp_all [negate,ValidChoice,InRange,refs]

private theorem known_port (get : Nat → Node A) (a b : Nat) (v : Bool) (i : Nat)
    (ok : known get a b = some (v,i)) : i=a ∨ i=b := by
  cases h : get a <;> cases k : get b <;> simp_all [known]

private theorem constantBound (g : Graph A) (back : Backward g) (i : Nat) (hi : i<g.length)
    (k : ScalarSource.Bin) (v : Bool) : ValidChoice g (fromConstant (ScalarConstruction.get g) k v i) := by
  simp only [fromConstant]
  split
  · exact negBound g back i hi
  · split
    · exact hi
    · simp [ValidChoice,InRange,refs]

theorem choose_valid (g : Graph A) (q : Node A) (back : Backward g) (ready : InRange g q) :
    ValidChoice g (choose g q) := by
  cases q with
  | literal | atom => exact ready
  | neg i => exact negBound g back i (ready i (by simp [refs]))
  | binary k a b =>
    have ha := ready a (by simp [refs])
    have hb := ready b (by simp [refs])
    change ValidChoice g (simplified (ScalarConstruction.get g) k a b)
    simp only [simplified]
    split
    · split
      · exact ha
      · simp [ValidChoice,InRange,refs]
    · split
      · simp [ValidChoice,InRange,refs]
      · cases found : known (ScalarConstruction.get g) a b with
        | none => exact ready
        | some pair =>
          obtain ⟨v,i⟩ := pair
          exact constantBound g back i (by rcases known_port _ _ _ _ _ found with rfl | rfl <;> assumption) k v

private theorem appended [DecidableEq A] (s : Arena A) (wf : WellFormed s)
    (q : Node A) (miss : lookup q s.entries = none) (ready : InRange s.nodes q) :
    WellFormed (⟨s.nodes++[q], (q,s.nodes.length)::s.entries⟩ : Arena A) := by
  constructor
  · intro key i
    change (if q = key then some s.nodes.length else lookup key s.entries) = some i ↔
      (s.nodes ++ [q])[i]? = some key
    by_cases old : i < s.nodes.length
    · rw [List.getElem?_append_left old]
      by_cases same : q = key
      · subst key
        have neq := Nat.ne_of_gt old
        have absent : s.nodes[i]? ≠ some q := fun h => by
          have := (wf.indexed q i).2 h
          rw [miss] at this; contradiction
        simp [neq,absent]
      · simpa [same] using wf.indexed key i
    · rw [List.getElem?_append_right (by omega)]
      have exhausted : s.nodes[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have absent : lookup key s.entries ≠ some i := fun h => by
        have := (wf.indexed key i).1 h
        rw [exhausted] at this; contradiction
      by_cases endAt : i = s.nodes.length
      · subst i; by_cases same : q=key <;> simp_all
      · have different : s.nodes.length ≠ i := Ne.symm endAt
        have later : 0 < i - s.nodes.length := by omega
        cases diff : i - s.nodes.length with
        | zero => omega
        | succ j => by_cases same : q = key <;> simp_all
  · intro i n atId j mem
    change (s.nodes ++ [q])[i]? = some n at atId
    by_cases old : i < s.nodes.length
    · rw [List.getElem?_append_left old] at atId
      exact wf.backwards i n atId j mem
    · rw [List.getElem?_append_right (by omega)] at atId
      cases d : i-s.nodes.length with
      | zero => simp [d] at atId; subst n; have := ready j mem; omega
      | succ k => simp [d] at atId

/-- Actual cache lookup obtains a Store.hit witness. A miss appends the exact
node at the previous graph length, caches that ID and gives Store.fresh.
Every old lookup remains valid under both graph and cache interpretations. -/
theorem store_refines [DecidableEq A] (s : Arena A) (wf : WellFormed s) (c : Choice A)
    (ready : ValidChoice s.nodes c) :
    Store s.nodes c (store s c).1.nodes (store s c).2 ∧ WellFormed (store s c).1 ∧
    ∀ (i : Nat) (n : Node A), s.nodes[i]? = some n → (store s c).1.nodes[i]? = some n := by
  cases c with
  | keep i => exact ⟨.keep ready,wf,fun _ _ h => h⟩
  | node q =>
    cases hit : lookup q s.entries with
    | some i =>
      simp only [store,hit,useHit,↓reduceIte]
      exact ⟨.hit ((wf.indexed q i).1 hit),wf,fun _ _ h => h⟩
    | none =>
      simp only [store,hit,nextIndex,appendKey,storeIndex,↓reduceIte]
      refine ⟨.fresh ready,appended s wf q hit ready,?_⟩
      intro i n prior
      simpa only [List.getElem?_append_left (List.getElem?_eq_some_iff.mp prior).choose] using prior

theorem insert_add [DecidableEq A] (s : Arena A) (wf : WellFormed s) (q : Node A)
    (ready : InRange s.nodes q) :
    Add s.nodes q (insert s q).1.nodes (insert s q).2 ∧ WellFormed (insert s q).1 ∧
    (∀ (i : Nat) (n : Node A), s.nodes[i]? = some n → (insert s q).1.nodes[i]? = some n) ∧
    (∀ i n, lookup n s.entries = some i → lookup n (insert s q).1.entries = some i) := by
  obtain ⟨add,ok,older⟩ := store_refines s wf _ (choose_valid s.nodes q wf.backwards ready)
  refine ⟨add,ok,older,?_⟩
  intro i n prior
  exact (ok.indexed n i).2 (older _ _ ((wf.indexed n i).1 prior))

/-- Each successful executable insertion constructs, rather than assumes,
the existing Add relation and therefore preserves semantic values at all
older IDs for every interpretation of its raw structural atom keys. -/
theorem insert_meaning [DecidableEq A] (s : Arena A) (wf : WellFormed s) (q : Node A)
    (ready : InRange s.nodes q) (atom : A → Bool) (old : Nat → Bool) (valid : Good atom old s.nodes) :
    ∃ next, Good atom next (insert s q).1.nodes ∧
      Extends old next s.nodes.length (insert s q).1.nodes.length ∧
      (insert s q).2 < (insert s q).1.nodes.length ∧ next (insert s q).2 = meaning atom old q :=
  add_sound valid (insert_add s wf q ready).1

/-- Check the active-graph operand precondition before each simulated call.
The theorem below starts with any established prefix, including the empty
cache used by translate, and preserves all its original indices. -/
def many [DecidableEq A] (s : Arena A) : List (Node A) → Option (Arena A)
  | [] => some s
  | q::more =>
    if (refs q).all (fun j => j < s.nodes.length) then many (insert s q).1 more else none

theorem many_indexed [DecidableEq A] (qs : List (Node A)) (s out : Arena A)
    (wf : WellFormed s) (done : many s qs = some out) :
    WellFormed out ∧ ∀ (i : Nat) (n : Node A), s.nodes[i]? = some n → out.nodes[i]? = some n := by
  induction qs generalizing s with
  | nil => cases done; exact ⟨wf,fun _ _ h => h⟩
  | cons q qs ih =>
    simp only [many] at done
    split at done
    next fresh =>
      have ok : InRange s.nodes q := by simpa [InRange] using fresh
      obtain ⟨_,next,old,_⟩ := insert_add s wf q ok
      obtain ⟨last,same⟩ := ih _ next done
      exact ⟨last,fun i n h => same i n (old i n h)⟩
    next => contradiction

/-- Concrete vector equality, including its length, decides actual Rust cache
identity. Interpreting the vector as a total coefficient function happens only
after lookup. No equality decision on mathematical row functions is needed. -/
theorem finite_row_add (s : Arena (List Int)) (wf : WellFormed s) (q : Node (List Int))
    (ready : InRange s.nodes q) :
    Add (StructuralProjection.graphMap Prefix.rowOf s.nodes) (StructuralProjection.nodeMap Prefix.rowOf q)
      (StructuralProjection.graphMap Prefix.rowOf (insert s q).1.nodes) (insert s q).2 :=
  StructuralProjection.map_add Prefix.rowOf (insert_add s wf q ready).1

end NativeProof.StructuralIntern
