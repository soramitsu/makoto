import audit.NativeProof.BinderTrace
import audit.NativeProof.DirectEquality

namespace NativeProof.TracedSequenceEquality
open ScalarConstruction ScalarNodes StructuralIntern BinderTrace BinderRead

abbrev Decls := Nat → Option (Nat × Kind)

/-- Ordinary nonlocal list variables use the Ukehi ID to obtain the declared
position, then read the actual element tag and finite row stored there. -/
def cached (s : State) (bound : Decls) (id : Nat) : Option DirectSequence.Cells := do
  let some (p,.list _) := bound id | none
  let some (.list tag row) := s.cache p | none
  return (tag,row)

def lists (rho : Nat → Source α) (bound : Decls) (id : Nat) : DirectSequence.Lists α :=
  match bound id with
  | some (p,.list _) => match rho p with | .seq tag xs => (tag,xs) | _ => (0,[])
  | _ => (0,[])

/-- The production row reserves an extra cell for the constant. Give every
unused coordinate an arbitrary valuation, including when the column cap
is smaller than the number of declarations. -/
def padding (n cap : Nat) (s : State) (free : Nat → Int) :=
  (List.range (min n cap - s.used.length)).map free

theorem cached_environment (n cap : Nat) (s : State) (rho : Nat → Source α) (bound : Decls)
    (inv : Invariant n cap rho s) (free : Nat → Int) (m : Nat → Bool)
    (truth : Truth s rho (padding n cap s free) m) :
    let xs := words s rho (padding n cap s free)
    ∀ k r, cached s bound k = some r → DirectSequence.Represents xs.length xs (lists rho bound k) r := by
  dsimp only
  have size : (words s rho (padding n cap s free)).length + 1 = s.width := by
    have room := inv.bound_count
    simp only [words, padding, List.length_append, List.length_map,List.length_range,inv.width]
    omega
  intro k row returned
  cases declared : bound k with
  | none => simp [cached,declared] at returned
  | some info =>
    obtain ⟨p,t⟩ := info
    cases t <;> simp [cached,declared] at returned
    case list el =>
      cases entry : s.cache p with
      | none => simp [entry] at returned
      | some v =>
        cases v <;> simp [entry] at returned
        case list tag r =>
          obtain rfl := returned
          have sem := inv.values _ _ entry _ m truth
          have w := inv.cache_width _ _ entry
          cases src : rho p <;> simp [src,BinderRead.Represents] at sem
          case seq other items =>
            exact ⟨by simpa [lists,declared,src] using sem.1,
              w.trans size.symm, by simpa [lists,declared,src,Makoto.Seq.len] using sem.2⟩

private def clip (m : Nat → Bool) (count i : Nat) := if i < count then m i else false

private theorem clipped (s : State) (rho : Nat → Source α) (tail : List Int) (m : Nat → Bool)
    (wf : WellFormed s.arena) (initial : Truth s rho tail m) :
    let next := clip m s.arena.nodes.length
    Truth s rho tail next ∧ Good (nonnegative (words s rho tail)) next (DirectEquality.graph s.arena) := by
  dsimp only
  let atom := fun (r : List Int) => decide (0 ≤ value (Prefix.rowOf r) (words s rho tail))
  have validRaw : Truth s rho tail (clip m s.arena.nodes.length) := by
    intro i q found
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    have same : ∀ j ∈ refs q, clip m s.arena.nodes.length j = m j := by
      intro j hj
      exact if_pos (Nat.lt_trans (wf.backwards i q found j hj) inside)
    have eq : meaning atom (clip m s.arena.nodes.length) q = meaning atom m q := by
      cases q <;> simp_all [meaning,refs]
    calc clip m s.arena.nodes.length i = m i := if_pos inside
         _ = meaning atom m q := initial i q found
         _ = _ := eq.symm
  refine ⟨validRaw, ?_, ?_, ?_⟩
  · intro i q atId
    simp only [DirectEquality.graph, StructuralProjection.graphMap,List.getElem?_map,Option.map_eq_some_iff] at atId
    obtain ⟨node,found,rfl⟩ := atId
    have h := validRaw i node found
    cases node <;> exact h
  · intro i q atId j refers
    simp only [DirectEquality.graph, StructuralProjection.graphMap,List.getElem?_map,Option.map_eq_some_iff] at atId
    obtain ⟨node,found,rfl⟩ := atId
    rw [StructuralProjection.refs_map] at refers
    simpa [DirectEquality.graph,StructuralProjection.graphMap] using
      Nat.lt_trans (wf.backwards i node found j refers) (List.getElem?_eq_some_iff.mp found).choose
  · intro i outside
    exact if_neg (Nat.not_lt_of_ge (by simpa [DirectEquality.graph,StructuralProjection.graphMap] using outside))

/-- Interpret the finite row keys and their projected arithmetic rows with
one valuation, including the false default beyond the final graph. -/
theorem graph_valuation (s : State) (rho : Nat → Source α) (tail : List Int)
    (wf : WellFormed s.arena) :
    ∃ m, Truth s rho tail m ∧ Good (nonnegative (words s rho tail)) m (DirectEquality.graph s.arena) := by
  obtain ⟨m,h⟩ := BinderTrace.realizable _ _ wf.backwards
  exact ⟨_,clipped s rho tail m wf h⟩

/-- Compose a run from the initially empty binder and graph state with both
sequence visits and their equality test on the very same final arena. Every
length gate recorded during those reads remains true after the equality
inserts its two atoms and conjunction. -/
theorem equality_after_trace {id : Nat} (requests : List Request) (n cap : Nat)
    (rho : Nat → Source α) (bound : Decls) (decl : Declarations bound n rho) (free : Nat → Int)
    (s : State) (out : DirectEquality.Arena)
    (trace : run bound cap (initial n cap) requests = some s)
    (a b : DirectSequence.Expr α)
    (done : DirectEquality.lowerPremise (words s rho (padding n cap s free)).length
      s.arena (cached s bound) a b = some (out,id))
    (equal : (DirectSequence.source (lists rho bound) a).2 = (DirectSequence.source (lists rho bound) b).2) :
    WellFormed out ∧ ∃ m, Good (nonnegative (words s rho (padding n cap s free))) m (DirectEquality.graph out) ∧
      id < out.nodes.length ∧ m id = true ∧ ∀ i ∈ s.lengths, m i = true := by
  let tail := padding n cap s free
  have inv := BinderTrace.from_empty requests n cap rho bound decl trace
  obtain ⟨prior, graphOk,_,_⟩ := realized requests n cap rho bound decl trace tail
  obtain ⟨truth,good⟩ := clipped s rho tail prior inv.arena graphOk
  have agree := cached_environment n cap s rho bound inv free _ truth
  simp only [DirectEquality.lowerPremise,bind,Option.bind_eq_some_iff] at done
  obtain ⟨left,l,right,r,selected⟩ := done
  split at selected
  · contradiction
  · obtain ⟨wf,m,model,extend,index,holds⟩ :=
      DirectEquality.sequence_equality s.arena out inv.arena _ _ good _ _ agree a b left right l r selected equal
    refine ⟨wf,m,model,index,holds,?_⟩
    intro i seen
    have wasTrue := inv.lengths i seen tail _ truth
    have inside : i < s.arena.nodes.length := by
      by_cases bounded : i < s.arena.nodes.length
      · exact bounded
      · simp [clip, bounded] at wasTrue
    exact (extend.old i inside).trans wasTrue

private def exampleDecl : Decls
  | 20 => some (1, .list 7)
  | 10 => some (0, .list 7)
  | _ => none

/-- Reverse declaration order, one intervening negation, and two separately
interned length comparisons feeding a fresh conjunction. -/
private def observed : Option (List Nat × List Nat × Nat × Nat) :=
    (do
      let s ← run exampleDecl 2 (initial 2 2) [
        .lookup 20 (fun _ => none), .node (.neg 0), .lookup 10 (fun _ => none)]
      let (out,root) ← DirectEquality.lowerPremise 2 s.arena (cached s exampleDecl)
        (.push (.var 20) (7 : Int)) (.push (.var 10) 7)
      return (s.used, s.lengths, root, out.nodes.length))


theorem reversed_columns : observed = some ([1,0],[0,2],5,6) := by decide +kernel

end NativeProof.TracedSequenceEquality
