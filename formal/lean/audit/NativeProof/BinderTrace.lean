import audit.NativeProof.BinderRead

namespace NativeProof.BinderTrace
open BinderRead StructuralIntern ScalarNodes ScalarConstruction

def words (s : State) (rho : Nat → Source α) (tail : List Int) :=
  s.used.map (encoding ∘ rho) ++ tail

def Truth (s : State) (rho : Nat → Source α) (tail : List Int) (m : Nat → Bool) :=
  valid (fun r => decide (0 ≤ value (Prefix.rowOf r) (words s rho tail))) m s.arena.nodes

def widthOK (width : Nat) : Val → Prop
  | .int r | .list _ r => r.length = width
  | .bool _ | .prop _ => True

/-- Cached values and length gates are interpreted at every extension of the
current storage. Reading a binder can consume any prefix of that free suffix. -/
structure Invariant (declarations cap : Nat) (rho : Nat → Source α) (s : State) : Prop where
  width : s.width = min declarations cap + 1
  unique : s.used.Nodup
  bound : ∀ p ∈ s.used, p < declarations
  present : ∀ p, p ∈ s.used ↔ ∃ v, s.cache p = some v
  arena : WellFormed s.arena
  values : ∀ p v, s.cache p = some v → ∀ tail m, Truth s rho tail m →
    Represents (words s rho tail) m v (rho p)
  lengths : ∀ i ∈ s.lengths, ∀ tail m, Truth s rho tail m → m i = true
  bound_count : s.used.length ≤ min declarations cap
  cache_width : ∀ p v, s.cache p = some v → widthOK s.width v

def initial (n cap : Nat) : State :=
  ⟨min n cap + 1, [], fun _ => none, StructuralIntern.empty _, []⟩

theorem empty_valid (n cap : Nat) (rho : Nat → Source α) : Invariant n cap rho (initial n cap) where
  width := rfl
  unique := by simp [initial]
  bound := by simp [initial]
  present := by simp [initial]
  arena := empty_good
  values := by simp [initial]
  lengths := by simp [initial]
  bound_count := by simp [initial]
  cache_width := by simp [initial]

private theorem count_positions (xs ys : List Nat) (distinct : xs.Nodup)
    (inBounds : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp distinct
    have present := inBounds x (by simp)
    have le := ih (ys.erase x) uniq (fun y hy =>
      (List.mem_erase_of_ne (show y ≠ x from fun eq => absent (eq ▸ hy))).mpr
        (inBounds y (by simp [hy])))
    have len := List.length_erase_of_mem present
    have pos := List.length_pos_of_mem present
    simpa using (show xs.length + 1 ≤ ys.length by omega)

private theorem fits {n cap : Nat} {s : State} {rho : Nat → Source α}
    (inv : Invariant n cap rho s) {p : Nat} (bound : p < n) (absent : p ∉ s.used)
    (room : s.used.length < cap) : s.used.length + 1 < s.width := by
  have le := count_positions (p::s.used) (List.range n) (List.nodup_cons.mpr ⟨absent,inv.unique⟩)
    (fun x hx => List.mem_range.mpr (by rcases List.mem_cons.mp hx with rfl|inUsed
                                        · exact bound
                                        · exact inv.bound _ inUsed))
  rw [inv.width]
  apply column_fits _ _ _ room
  simpa using le

private theorem fresh_shape (s out : State) (p : Nat) (t : Kind) (v : Val)
    (wf : WellFormed s.arena) (done : fresh s p t = some (out,v)) :
    out.width = s.width ∧ WellFormed out.arena ∧
    (∀ (i : Nat) (n : Node (List Int)), s.arena.nodes[i]? = some n → out.arena.nodes[i]? = some n) ∧
    (∀ i ∈ out.lengths, i ∈ s.lengths ∨
      ((∃ e, t = .list e) ∧
        out.arena.nodes[i]? = some (.atom (cells s.width s.used.length)))) := by
  let q := Node.atom (cells s.width s.used.length)
  have ⟨add,well,old,_⟩ := insert_add s.arena wf q (by simp [q,InRange,refs])
  have h : Store s.arena.nodes (.node q) (StructuralIntern.insert s.arena q).1.nodes
      (StructuralIntern.insert s.arena q).2 := add
  have stored {g out : Graph (List Int)} {r : List Int} {i : Nat}
      (h : Store g (.node (.atom r)) out i) : out[i]? = some (.atom r) := by
    cases h with | hit found => exact found | fresh => simp
  have node := stored h
  cases t with
  | other => simp [fresh] at done
  | int =>
    simp [fresh] at done; obtain ⟨rfl,rfl⟩ := done
    exact ⟨rfl,wf,fun _ _ h => h,fun _ h => Or.inl h⟩
  | bool | prop =>
    simp [fresh] at done; obtain ⟨rfl,rfl⟩ := done
    exact ⟨rfl,well,old,fun _ h => Or.inl h⟩
  | list el =>
    simp [fresh,BinderReadSource.recordActualGate] at done; obtain ⟨rfl,rfl⟩ := done
    refine ⟨rfl,well,old,?_⟩
    intro i member
    rcases List.mem_append.mp member with prior|last
    · exact Or.inl prior
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inr ⟨⟨el,rfl⟩,node⟩

theorem extend (inv : Invariant n cap rho s) (p : Nat) (declared : p < n)
    (miss : s.cache p = none) (room : s.used.length < cap)
    (done : fresh s p (kind (rho p)) = some (out,v)) : Invariant n cap rho out := by
  have absent : p ∉ s.used := by
    intro mem
    obtain ⟨w,seen⟩ := (inv.present p).mp mem
    rw [miss] at seen; contradiction
  have space := fits inv declared absent room
  obtain ⟨width,wf,old,ls⟩ := fresh_shape _ _ _ _ _ inv.arena done
  obtain ⟨cached,used,others⟩ := cache_added _ _ _ _ _ done
  have data : ∀ tail, words out rho tail = words s rho (encoding (rho p)::tail) := by
    intro tail; simp [words,used]
  have previous : ∀ tail m, Truth out rho tail m → Truth s rho (encoding (rho p)::tail) m := by
    intro tail m valid i q found
    have accepted := valid i q (old _ _ found)
    unfold Truth at valid
    simpa only [data] using accepted
  refine ⟨width.trans inv.width,?_,?_,?_,wf,?_,?_,?_,?_⟩
  · simp [used,List.nodup_append,inv.unique]
    exact fun _ mem same => absent (same ▸ mem)
  · intro q mem
    rw [used] at mem
    rcases List.mem_append.mp mem with before|last
    · exact inv.bound _ before
    · simpa [List.mem_singleton.mp last] using declared
  · intro q
    by_cases eq : q = p
    · subst q; simp [used,cached]
    · simp [used,eq,others q eq,inv.present q]
  · intro q w found tail m truth
    by_cases eq : q = p
    · subst q
      rw [cached] at found
      cases found
      exact source_value _ _ _ inv.arena space _ _ done _ _ truth
    · rw [others q eq] at found
      rw [data]
      exact inv.values _ _ found _ _ (previous tail m truth)
  · intro i member tail m valid
    rcases ls i member with prior | ⟨tag,atRoot⟩
    · exact inv.lengths _ prior _ _ (previous tail m valid)
    · have sem := valid _ _ atRoot
      change m i = decide (0 ≤ value (Prefix.rowOf (cells s.width s.used.length)) (words out rho tail)) at sem
      have coord : StorageColumns.basis (s.used.length+1) = ScalarDag.coordinate s.used.length := by
        funext j; simp [StorageColumns.basis, StorageColumns.writeBasis, StorageColumns.constant,
          StorageColumns.clearTail, ScalarDag.coordinate]
      rw [basis_row _ _ space,coord, ScalarDag.coordinate_value _ _ (by simp [words,used])] at sem
      cases src : rho p <;> simp [src,kind] at tag
      simpa [words,used,src,encoding] using sem
  · rw [used]
    simp only [List.length_append,List.length_singleton]
    rw [inv.width] at space
    omega
  · intro pos w found
    by_cases same : pos = p
    · subst pos
      rw [cached] at found
      cases found
      cases t : kind (rho p) <;> simp [t,fresh,BinderReadSource.boolResult] at done <;>
        obtain ⟨rfl,rfl⟩ := done <;> simp [widthOK,cells]
    · rw [others pos same] at found
      rw [width]; exact inv.cache_width _ _ found


/-- Ukehi's declaration table maps a scoped ID to its original position
and type. An unsupported declaration is rejected by read before use. -/
def Declarations (bound : Nat → Option (Nat × Kind)) (n : Nat) (rho : Nat → Source α) :=
  ∀ id p t, bound id = some (p,t) → t ≠ .other → p < n ∧ t = kind (rho p)

theorem after_read (s out : State) (cap id : Nat) (rho : Nat → Source α)
    (inv : Invariant n cap rho s) (locals : Nat → Option Val) (bound : Nat → Option (Nat × Kind))
    (decl : Declarations bound n rho) (done : read locals bound cap id s = some (out,v)) :
    Invariant n cap rho out ∧
    (out.used = s.used ∨ ∃ p, out.used = s.used ++ [p] ∧ p ∉ s.used) := by
  cases localAt : locals id with
  | some w =>
    rw [local_read _ _ _ _ _ _ localAt] at done
    cases done; exact ⟨inv,Or.inl rfl⟩
  | none =>
    cases atId : bound id with
    | none => rw [missing_refused _ _ _ _ _ localAt atId] at done; contradiction
    | some pair =>
      obtain ⟨p,t⟩ := pair
      by_cases bad : t = .other
      · subst t; rw [unsupported_refused _ _ _ _ _ _ localAt atId] at done; contradiction
      cases hit : s.cache p with
      | some w =>
        rw [cached_read _ _ _ _ _ _ _ _ localAt atId bad hit] at done
        cases done; exact ⟨inv,Or.inl rfl⟩
      | none =>
        by_cases room : s.used.length < cap
        · rw [fresh_read _ _ _ _ _ _ _ localAt atId bad hit room] at done
          obtain ⟨inRange,typed⟩ := decl id p t atId bad
          rw [typed] at done
          refine ⟨extend inv p inRange hit room done,Or.inr ⟨p,(cache_added _ _ _ _ _ done).2.1,?_⟩⟩
          intro present
          obtain ⟨w,entry⟩ := (inv.present p).mp present
          rw [hit] at entry; contradiction
        · simp [BinderRead.read,localAt,atId,bad,hit,BinderReadSource.capExclusive,Nat.le_of_not_gt room] at done
          cases done

/-- Any nonlocal read returns its declared source value, including cache
hits after arbitrarily many graph insertions or intervening binder reads. -/
theorem nonlocal_value (s out : State) (cap id : Nat) (rho : Nat → Source α)
    (inv : Invariant n cap rho s) (locals : Nat → Option Val) (bound : Nat → Option (Nat × Kind))
    (decl : Declarations bound n rho) (noLocal : locals id = none) (atId : bound id = some (p,t))
    (done : read locals bound cap id s = some (out,v)) (tail : List Int) (m : Nat → Bool)
    (truth : Truth out rho tail m) : Represents (words out rho tail) m v (rho p) := by
  apply read_sound s out locals bound id cap rho (rho p) v tail m inv.arena _ _ _ _ done truth
  · intro pos ty found miss room
    have supported : ty ≠ .other := by
      rintro rfl
      rw [unsupported_refused _ _ _ _ _ _ noLocal found] at done
      contradiction
    have range := (decl id pos ty found supported).1
    apply fits inv range _ room
    intro member
    obtain ⟨w,present⟩ := (inv.present pos).mp member
    rw [miss] at present; contradiction
  · simp [noLocal]
  · intro pos ty w same cached
    rw [atId] at same; cases same
    have original := inv.values _ _ cached
    have supported : t ≠ .other := by
      rintro rfl
      rw [unsupported_refused _ _ _ _ _ _ noLocal atId] at done
      contradiction
    rw [cached_read _ _ _ _ _ _ _ _ noLocal atId supported cached] at done
    cases done
    exact original _ _ truth
  · intro pos ty same supported
    rw [atId] at same; cases same
    exact ⟨(decl id p t atId supported).2,rfl⟩

/-- A node request produced between variable reads can append to the arena
or reuse an earlier index. Neither case changes the meaning of stored facts. -/
theorem after_node (s : State) (inv : Invariant n cap rho s) (q : Node (List Int))
    (ready : InRange s.arena.nodes q) :
    Invariant n cap rho {s with arena := (StructuralIntern.insert s.arena q).1} := by
  obtain ⟨_,wf,old,_⟩ := insert_add s.arena inv.arena q ready
  let out := {s with arena := (StructuralIntern.insert s.arena q).1}
  have prior : ∀ tail m, Truth out rho tail m → Truth s rho tail m :=
    fun _ _ truth i node h => truth i node (old i node h)
  exact ⟨inv.width,inv.unique,inv.bound,inv.present,wf,
    fun p v hit tail m truth => inv.values p v hit tail m (prior tail m truth),
    fun i mem tail m truth => inv.lengths i mem tail m (prior tail m truth),inv.bound_count,inv.cache_width⟩

inductive Request where
  | lookup (id : Nat) (locals : Nat → Option Val)
  | node (q : Node (List Int))

def run (bound : Nat → Option (Nat × Kind)) (cap : Nat) (s : State) : List Request → Option State
  | [] => some s
  | .lookup id locals :: requests => do
    let (next,_) ← read locals bound cap id s
    run bound cap next requests
  | .node q :: requests =>
    if (refs q).all (fun j => j < s.arena.nodes.length)
    then run bound cap {s with arena := (StructuralIntern.insert s.arena q).1} requests
    else none

theorem trace (requests : List Request) (n cap : Nat) (rho : Nat → Source α)
    (bound : Nat → Option (Nat × Kind)) (decl : Declarations bound n rho) (s out : State)
    (inv : Invariant n cap rho s) (done : run bound cap s requests = some out) :
    Invariant n cap rho out ∧ ∃ added, out.used = s.used ++ added := by
  induction requests generalizing s with
  | nil => cases done; exact ⟨inv,[],by simp⟩
  | cons request rs ih =>
    cases request with
    | lookup id ls =>
      cases readAt : read ls bound cap id s with
      | none => simp [run,readAt] at done
      | some pair =>
        obtain ⟨next,v⟩ := pair
        obtain ⟨nextInv,former⟩ := after_read s next cap id rho inv ls bound decl readAt
        obtain ⟨last,extra,layout⟩ := ih next nextInv (by simpa [run,readAt] using done)
        refine ⟨last,?_⟩
        rcases former with same | ⟨p,extraOne,_⟩
        · exact ⟨extra,same ▸ layout⟩
        · exact ⟨p::extra,by simpa [extraOne] using layout⟩
    | node q =>
      simp only [run] at done
      split at done
      next valid =>
        exact ih {s with arena := (StructuralIntern.insert s.arena q).1}
          (after_node s inv q (by simpa [InRange] using valid)) done
      next => contradiction

theorem from_empty (requests : List Request) (n cap : Nat) (rho : Nat → Source α)
    (bound : Nat → Option (Nat × Kind)) (decl : Declarations bound n rho)
    (done : run bound cap (initial n cap) requests = some out) : Invariant n cap rho out :=
  (trace requests n cap rho bound decl _ _ (empty_valid _ _ _) done).1

/-- Reusing a list binder whose earlier traversal later omitted its premise
returns the very same row without allocating a second root or column. This
applies at capacity and for any intervening successful trace. -/
theorem repeat_read (s : State) (inv : Invariant n cap rho s) (id p : Nat) (t : Kind)
    (locals : Nat → Option Val) (bound : Nat → Option (Nat × Kind))
    (noLocal : locals id = none) (atId : bound id = some (p,t)) (supported : t ≠ .other)
    (prior : p ∈ s.used) :
    ∃ v, read locals bound cap id s = some (s,v) ∧
      ∀ tail m, Truth s rho tail m → Represents (words s rho tail) m v (rho p) := by
  obtain ⟨v,entry⟩ := (inv.present p).mp prior
  exact ⟨v,cached_read _ _ _ _ _ _ _ _ noLocal atId supported entry,inv.values p v entry⟩

theorem realizable (atom : A → Bool) (g : Graph A) (back : Backward g) :
    ∃ m, valid atom m g := by
  have rev (xs : Graph A) (backwards : Backward xs.reverse) : ∃ m, valid atom m xs.reverse := by
    induction xs with
    | nil => exact ⟨fun _ => false, by simp [valid]⟩
    | cons last rest ih =>
      simp only [List.reverse_cons] at backwards ⊢
      let prev := rest.reverse
      have older : Backward prev := by
        intro i n found
        apply backwards i n
        rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
      obtain ⟨before,ok⟩ := ih older
      obtain ⟨after,agree,_,_,_⟩ := append_sound atom before prev last ok
        (fun i n found j port => Nat.lt_trans (older i n found j port)
          (List.getElem?_eq_some_iff.mp found).choose)
        (backwards prev.length last (by simp [prev]))
      exact ⟨after,agree⟩
  simpa using rev g.reverse (by simpa using back)

/-- Every source valuation, including arbitrary unused coordinates, has one
joint graph valuation realizing all retained cache entries and length roots. -/
theorem realized (requests : List Request) (n cap : Nat) (rho : Nat → Source α)
    (bound : Nat → Option (Nat × Kind)) (decl : Declarations bound n rho)
    (done : run bound cap (initial n cap) requests = some out) (tail : List Int) :
    ∃ m, Truth out rho tail m ∧
      (∀ p v, out.cache p = some v → Represents (words out rho tail) m v (rho p)) ∧
      ∀ i ∈ out.lengths, m i = true := by
  have finish := from_empty requests n cap rho bound decl done
  obtain ⟨m,truth⟩ := realizable (fun r => decide (0 ≤ value (Prefix.rowOf r) (words out rho tail)))
    out.arena.nodes finish.arena.backwards
  exact ⟨m,truth,fun p v h => finish.values p v h tail m truth,
    fun i hi => finish.lengths i hi tail m truth⟩

private def twoBinders : Nat → Option (Nat × Kind)
  | 2 => some (1,.list 9)
  | 3 => some (0,.int)
  | _ => none

/-- An interrupted visit allocates one list before an unrelated scalar and graph
request. The final visit at full capacity recovers the same list gate. -/
theorem retained_list_example :
    (run twoBinders 2 (initial 2 2) [
      .lookup 2 (fun _ => none), .node (.neg 0), .lookup 3 (fun _ => none),
      .lookup 2 (fun _ => none)]).map (fun s => (s.used,s.lengths,s.cache 1)) =
      some ([1,0],[0], some (.list 9 [0,1,0])) := by decide

end NativeProof.BinderTrace
