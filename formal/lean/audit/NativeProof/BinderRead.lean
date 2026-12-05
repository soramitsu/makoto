import audit.NativeProof.BinderReadSource
import audit.NativeProof.SequenceRoots
import audit.NativeProof.StructuralIntern

namespace NativeProof.BinderRead
open BinderReadSource StructuralIntern ScalarNodes ScalarConstruction

inductive Kind where | int | bool | prop | list (element : Nat) | other
  deriving DecidableEq

inductive Val where
  | int (row : List Int) | bool (id : Nat) | prop (id : Nat)
  | list (element : Nat) (row : List Int)
  deriving DecidableEq

structure State where
  width : Nat
  used : List Nat
  cache : Nat → Option Val
  arena : Arena (List Int)
  lengths : List Nat

def cells (width slot : Nat) : List Int :=
  (List.range width).map (fun j => if j = (if writeCoordinate then slot+1 else 0) then 1 else 0)

/-- The variable coefficient of a basis vector is 1. After any zero
prefix the production gcd loop stops at this coefficient without modifying the row. -/
def basisDivisor (acc : Nat) : List Int → Nat
  | [] => acc
  | x::xs =>
    let divisor := Nat.gcd acc x.natAbs
    if divisor = 1 then 1 else basisDivisor divisor xs

theorem unit_reduction (values : List Int) (acc : Nat) (unit : (1:Int) ∈ values) :
    basisDivisor acc values = 1 := by
  induction values generalizing acc with
  | nil => cases unit
  | cons x xs ih =>
    rcases List.mem_cons.mp unit with eq | rest
    · subst x; simp [basisDivisor]
    · simp only [basisDivisor]; split
      · rfl
      · exact ih _ rest

theorem basis_normalization (width slot : Nat) (fits : slot + 1 < width) :
    (1:Int) ∈ (cells width slot).tail ∧ basisDivisor 0 (cells width slot).tail = 1 := by
  have atSlot : (cells width slot).tail[slot]? = some 1 := by
    simp [cells, List.getElem?_tail, fits, writeCoordinate]
  have one := List.mem_of_getElem? atSlot
  exact ⟨one, unit_reduction _ _ one⟩

theorem basis_row (w k : Nat) (fits : k+1 < w) :
    Prefix.rowOf (cells w k) = StorageColumns.basis (k+1) := by
  funext j
  by_cases inside : j < w
  · simp [Prefix.rowOf, cells, inside, writeCoordinate,
      StorageColumns.basis, StorageColumns.writeBasis, StorageColumns.constant, StorageColumns.clearTail]
  · have diff : j ≠ k+1 := by omega
    simp [Prefix.rowOf, cells, inside, writeCoordinate, diff,
      StorageColumns.basis, StorageColumns.writeBasis, StorageColumns.constant, StorageColumns.clearTail]

/-- The projected finite basis is inserted into the same executable graph
cache as other nonconstant nonnegative atoms. -/
theorem inserted_basis (arena : Arena (List Int)) (good : WellFormed arena) (w k : Nat)
    (fits : k+1 < w) :
    let (a,i) := StructuralIntern.insert arena (.atom (cells w k))
    WellFormed a ∧
      (StructuralProjection.graphMap Prefix.rowOf a.nodes)[i]? =
        some (.atom (StorageColumns.basis (k+1))) := by
  have ⟨add,wf,_,_⟩ := insert_add arena good (.atom (cells w k)) (by simp [InRange,refs])
  let result := StructuralIntern.insert arena (.atom (cells w k))
  have stored : Store arena.nodes (.node (.atom (cells w k))) result.1.nodes result.2 := add
  have extract {g out : Graph (List Int)} {r : List Int} {j : Nat}
      (h : Store g (.node (.atom r)) out j) : out[j]? = some (.atom r) := by
    cases h with
    | hit found => exact found
    | fresh => simp
  have atNode := extract stored
  refine ⟨wf, ?_⟩
  change (StructuralProjection.graphMap Prefix.rowOf result.1.nodes)[result.2]? = _
  simp [StructuralProjection.graphMap, List.getElem?_map, atNode,
    StructuralProjection.nodeMap, basis_row w k fits]

def fresh (s : State) (position : Nat) (sort : Kind) : Option (State × Val) := do
  let k := s.used.length
  let row := cells s.width k
  let (a,i) := StructuralIntern.insert s.arena (.atom row)
  let (arena, roots, v) ← match sort with
    | .int => some (s.arena, s.lengths, Val.int row)
    | .bool => some (a, s.lengths, if boolResult then Val.bool i else Val.prop i)
    | .prop => some (a, s.lengths, Val.prop i)
    | .list element => some (a, s.lengths ++ [if recordActualGate then i else 0], Val.list element row)
    | .other => none
  return (⟨s.width, s.used ++ [position], fun p => if p = position then some v else s.cache p,
    arena, roots⟩, v)

def read (locals : Nat → Option Val) (bound : Nat → Option (Nat × Kind))
    (cap id : Nat) (s : State) : Option (State × Val) := do
  if let some val := locals id then
    if returnLocal then return (s,val) else failure
  let (position,sort) ← bound id
  if sort == .other then failure
  if let some val := s.cache position then
    if returnCached then return (s,val) else failure
  if (if capExclusive then s.used.length >= cap else s.used.length > cap) then failure
  fresh s position sort

theorem local_read (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (s : State) (cap id : Nat) (v : Val) (hit : l id = some v) :
    read l b cap id s = some (s,v) := by simp [read,hit,returnLocal]

theorem cached_read (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (s : State) (cap id p : Nat) (t : Kind) (v : Val) (noLocal : l id = none)
    (bound : b id = some (p,t)) (supported : t ≠ .other) (hit : s.cache p = some v) :
    read l b cap id s = some (s,v) := by simp [read,noLocal,bound,supported,hit,returnCached]

theorem full_refused (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (s : State) (id p : Nat) (t : Kind) (noLocal : l id = none) (bound : b id = some (p,t))
    (supported : t ≠ .other) (miss : s.cache p = none) :
    read l b s.used.length id s = none := by simp [read,noLocal,bound,supported,miss,capExclusive]

theorem unsupported_refused (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (s : State) (cap id p : Nat) (noLocal : l id = none) (bound : b id = some (p,.other)) :
    read l b cap id s = none := by simp [read,noLocal,bound]

theorem missing_refused (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (s : State) (cap id : Nat) (noLocal : l id = none) (missing : b id = none) :
    read l b cap id s = none := by simp [read,noLocal,missing]

theorem fresh_read (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (s : State) (id p cap : Nat) (t : Kind) (noLocal : l id = none) (bound : b id = some (p,t))
    (supported : t ≠ .other) (miss : s.cache p = none) (room : s.used.length < cap) :
    read l b cap id s = fresh s p t := by
  simp [read,noLocal,bound,supported,miss,capExclusive,Nat.not_le_of_gt room]

theorem tag_bool (s : State) (p : Nat) :
    (fresh s p .bool).map Prod.snd =
      some (.bool (StructuralIntern.insert s.arena (.atom (cells s.width s.used.length))).2) := by
  simp [fresh,boolResult]

theorem tag_prop (s : State) (p : Nat) :
    (fresh s p .prop).map Prod.snd =
      some (.prop (StructuralIntern.insert s.arena (.atom (cells s.width s.used.length))).2) := rfl

theorem tag_int (s : State) (p : Nat) :
    (fresh s p .int).map Prod.snd = some (.int (cells s.width s.used.length)) := rfl

theorem cache_added (s : State) (p : Nat) (t : Kind) (out : State) (v : Val)
    (done : fresh s p t = some (out,v)) :
    out.cache p = some v ∧ out.used = s.used ++ [p] ∧
      ∀ q, q ≠ p → out.cache q = s.cache q := by
  cases t <;> simp [fresh] at done <;> obtain ⟨rfl,rfl⟩ := done <;> simp +contextual

/-- A fresh list read creates exactly the gate required by the scheduler
and returns a sequence of the original element carrier and allocated row. -/
theorem lists (s : State) (p element : Nat) (env : Nat → SequenceRoots.Binding α)
    (xs : List α) (isList : env p = .sequence xs) (wf : WellFormed s.arena)
    (fits : s.used.length + 1 < s.width) (out : State) (v : Val)
    (done : fresh s p (.list element) = some (out,v)) :
    let i := (StructuralIntern.insert s.arena (.atom (cells s.width s.used.length))).2
    v = .list element (cells s.width s.used.length) ∧ out.lengths = s.lengths ++ [i] ∧
      SequenceRoots.RecordedAt env out.used (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes)
        ⟨i,p,s.used.length,xs.length⟩ := by
  obtain ⟨_,gate⟩ := inserted_basis s.arena wf s.width s.used.length fits
  simp [fresh,recordActualGate] at done
  obtain ⟨rfl,rfl⟩ := done
  exact ⟨rfl,rfl,xs,isList,rfl,by simp,gate⟩

inductive Source (α : Type) where
  | num (z : Int) | boolean (b : Bool) | proposition (truth : Bool) | seq (element : Nat) (data : List α)

def encoding : Source α → Int
  | .num z => z
  | .boolean b | .proposition b => if b then 0 else -1
  | .seq _ xs => xs.length

def kind : Source α → Kind
  | .num _ => .int | .boolean _ => .bool | .proposition _ => .prop | .seq el _ => .list el

def Represents (storage : List Int) (m : Nat → Bool) : Val → Source α → Prop
  | .int r, .num z => value (Prefix.rowOf r) storage = z
  | .bool i, .boolean b | .prop i, .proposition b => m i = b
  | .list el r, .seq other xs => el = other ∧ value (Prefix.rowOf r) storage = (xs.length : Int)
  | _, _ => False

/-- The final graph valuation may include new bindings allocated after the read.
The resulting value agrees with the declaration for every choice of that suffix. -/
theorem source_value (s : State) (p : Nat) (rho : Nat → Source α)
    (wf : WellFormed s.arena) (fits : s.used.length + 1 < s.width) (out : State) (v : Val)
    (done : fresh s p (kind (rho p)) = some (out,v)) (unused : List Int) (m : Nat → Bool)
    (valid : ScalarNodes.valid (fun r => decide (0 ≤ value (Prefix.rowOf r)
      (out.used.map (encoding ∘ rho) ++ unused))) m out.arena.nodes) :
    Represents (out.used.map (encoding ∘ rho) ++ unused) m v (rho p) := by
  let k := s.used.length
  let data := (s.used ++ [p]).map (encoding ∘ rho) ++ unused
  have coord : StorageColumns.basis (k+1) = ScalarDag.coordinate k := by
    funext j; simp [StorageColumns.basis, StorageColumns.writeBasis, StorageColumns.constant,
      StorageColumns.clearTail, ScalarDag.coordinate]
  have atIndex : value (Prefix.rowOf (cells s.width k)) data = encoding (rho p) := by
    rw [basis_row _ _ fits, coord, ScalarDag.coordinate_value data k (by simp [k,data])]
    simp [data,k]
  let pair := StructuralIntern.insert s.arena (.atom (cells s.width k))
  have stored : Store s.arena.nodes (.node (.atom (cells s.width k))) pair.1.nodes pair.2 :=
    (insert_add s.arena wf (.atom (cells s.width k)) (by simp [InRange,refs])).1
  have gateOf {g out : Graph (List Int)} {r : List Int} {j : Nat}
      (h : Store g (.node (.atom r)) out j) : out[j]? = some (.atom r) := by
    cases h with
    | hit e => exact e
    | fresh => simp
  have gate := gateOf stored
  cases src : rho p with
  | num z =>
    simp [src,kind,fresh] at done
    obtain ⟨rfl,rfl⟩ := done
    simpa [Represents,data,k,src,encoding] using atIndex
  | seq el xs =>
    simp [src,kind,fresh] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨rfl,by simpa [data,k,src,encoding] using atIndex⟩
  | boolean b | proposition b =>
    simp [src,kind,fresh,boolResult] at done
    obtain ⟨rfl,rfl⟩ := done
    have val := valid _ _ gate
    change m pair.2 = decide (0 ≤ value (Prefix.rowOf (cells s.width k)) data) at val
    rw [atIndex,src] at val
    cases b <;> simpa [Represents,encoding,k,pair] using val

theorem column_fits (used cap declarations : Nat) (budget : used < cap)
    (remaining : used < declarations) : used + 1 < min declarations cap + 1 := by omega

/-- Cached and lexically scoped values carry their previously established
interpretations. A successful fresh read establishes its own interpretation
directly from the declared type and source valuation. -/
theorem read_sound (s out : State) (l : Nat → Option Val) (b : Nat → Option (Nat × Kind))
    (id cap : Nat) (rho : Nat → Source α) (src : Source α) (v : Val)
    (unused : List Int) (m : Nat → Bool)
    (wf : WellFormed s.arena)
    (width : ∀ p t, b id = some (p,t) → s.cache p = none → s.used.length < cap →
      s.used.length + 1 < s.width)
    (localOk : ∀ v, l id = some v → Represents (s.used.map (encoding ∘ rho) ++ unused) m v src)
    (cacheOk : ∀ p t v, b id = some (p,t) → s.cache p = some v →
      Represents (s.used.map (encoding ∘ rho) ++ unused) m v src)
    (decl : ∀ p t, b id = some (p,t) → t ≠ .other → t = kind (rho p) ∧ rho p = src)
    (done : read l b cap id s = some (out,v))
    (valid : ScalarNodes.valid (fun r => decide (0 ≤ value (Prefix.rowOf r)
      (out.used.map (encoding ∘ rho) ++ unused))) m out.arena.nodes) :
    Represents (out.used.map (encoding ∘ rho) ++ unused) m v src := by
  cases loc : l id with
  | some original =>
    rw [local_read l b s cap id original loc] at done
    cases done
    exact localOk _ loc
  | none =>
    cases bound : b id with
    | none => rw [missing_refused l b s cap id loc bound] at done; contradiction
    | some pr =>
      obtain ⟨p,t⟩ := pr
      by_cases bad : t = .other
      · subst t; rw [unsupported_refused l b s cap id p loc bound] at done; contradiction
      cases cached : s.cache p with
      | some original =>
        rw [cached_read l b s cap id p t original loc bound bad cached] at done
        cases done
        exact cacheOk _ _ _ bound cached
      | none =>
        by_cases room : s.used.length < cap
        · rw [fresh_read l b s id p cap t loc bound bad cached room] at done
          obtain ⟨tag,source⟩ := decl p t bound bad
          rw [tag] at done
          rw [← source]
          exact source_value s p rho wf (width p t bound cached room) out v done unused m valid
        · simp [read,loc,bound,bad,cached,capExclusive,Nat.le_of_not_gt room] at done
          cases done

end NativeProof.BinderRead
