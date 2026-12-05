import audit.NativeProof.BinderTrace

namespace NativeProof.MixedDeclarations
open BinderRead

abbrev Decl := Nat × Kind
abbrev Table := Nat → Option (Nat × Kind)

def maxBinders : Nat := 4096
def maxHyps : Nat := 128
def maxVars : Nat := 64

def put (table : Table) (id p : Nat) (t : Kind) : Table :=
  fun i => if i = id then some (p,t) else table i

/-- Declarations are consumed in source order. A previous entry at the same
ID rejects the whole goal before the claim or any hypothesis is visited. -/
def scan (p : Nat) (table : Table) : List Decl → Option Table
  | [] => some table
  | (id,t)::more =>
    if (table id).isSome then none else scan (p+1) (put table id p t) more

def «initialize» (ds : List Decl) (hyps : Nat) : Option Table :=
  if ds.length > maxBinders || hyps > maxHyps then none else scan 0 (fun _ => none) ds

def Typed (ds : List Decl) (rho : Nat → Source α) :=
  ∀ p id t, ds[p]? = some (id,t) → t ≠ .other → t = kind (rho p)

private def Exact (ds : List Decl) (table : Table) :=
  ∀ id p t, table id = some (p,t) ↔ ds[p]? = some (id,t)

private theorem appended {id : Nat} (ds : List Decl) (table : Table) (exactAt : Exact ds table)
    (unused : table id = none) (t : Kind) : Exact (ds ++ [(id,t)]) (put table id ds.length t) := by
  intro i p k
  by_cases previous : p < ds.length
  · rw [List.getElem?_append_left previous]
    by_cases same : i = id
    · subst i
      have absent : ds[p]? ≠ some (id,k) := fun eq => by
        have entry := (exactAt id p k).2 eq; rw [unused] at entry; contradiction
      simp [put,show ds.length ≠ p from by omega,absent]
    · simpa [put,same] using exactAt i p k
  · rw [List.getElem?_append_right (show ds.length ≤ p by omega)]
    have noPrior : table i ≠ some (p,k) := fun it => by
      have cell := (exactAt i p k).1 it
      rw [List.getElem?_eq_none_iff.mpr (show ds.length ≤ p by omega)] at cell; contradiction
    by_cases final : p = ds.length
    · subst p
      by_cases same : i = id
      · subst i; simp [put]
      · simp [put,same,Ne.symm same,noPrior]
    · have late : 0 < p - ds.length := by omega
      cases d : p - ds.length with
      | zero => omega
      | succ k' =>
        by_cases same : i = id
        · subst i; simp [put,Ne.symm final]
        · simp [put,same,noPrior]

private theorem complete_table (remaining : List Decl) (ds : List Decl) (table out : Table)
    (agrees : Exact ds table) (done : scan ds.length table remaining = some out) :
    Exact (ds ++ remaining) out := by
  induction remaining generalizing ds table with
  | nil => cases done; simpa using agrees
  | cons pair rest ih =>
    obtain ⟨id,t⟩ := pair
    cases found : table id with
    | some prior => simp [scan,found] at done
    | none =>
      have good := appended ds table agrees found t
      have later := ih (ds ++ [(id,t)]) _ good (by simpa [scan,found] using done)
      simpa using later

theorem position {ds : List Decl} {hyps : Nat} {table : Table} {id p : Nat} {t : Kind}
    (built : «initialize» ds hyps = some table) : table id = some (p,t) ↔ ds[p]? = some (id,t) := by
  simp only [«initialize»] at built; split at built
  · contradiction
  · have e : Exact [] (fun _ => none) := by simp [Exact]
    exact complete_table ds [] _ table e built id p t

theorem declarations {ds : List Decl} {hyps : Nat} {table : Table} {rho : Nat → Source α}
    (built : «initialize» ds hyps = some table) (typed : Typed ds rho) :
    BinderTrace.Declarations table ds.length rho := by
  intro id p t found supported
  have atIndex := (position built).1 found
  exact ⟨(List.getElem?_eq_some_iff.mp atIndex).choose, typed _ _ _ atIndex supported⟩

private theorem scan_domain (ds : List Decl) (p : Nat) (table : Table) :
    (scan p table ds).isSome = true ↔
      (ds.map Prod.fst).Nodup ∧ ∀ id ∈ ds.map Prod.fst, table id = none := by
  induction ds generalizing table p with
  | nil => simp [scan]
  | cons pair rest ih =>
    obtain ⟨id,t⟩ := pair
    cases first : table id with
    | some old => simp [scan,first]
    | none =>
      rw [scan]
      simp only [first,Option.isSome_none,Bool.false_eq_true,↓reduceIte,ih,List.map_cons,List.nodup_cons]
      constructor
      · rintro ⟨unique,disjoint⟩
        have no : id ∉ rest.map Prod.fst := fun seen => by
          have h := disjoint id seen; simp [put] at h
        refine ⟨⟨no,unique⟩,?_⟩
        intro i mem
        rcases List.mem_cons.mp mem with rfl|old
        · exact first
        · have diff : i ≠ id := fun eq => no (eq ▸ old)
          simpa [put,show i ≠ id from diff] using disjoint i old
      · rintro ⟨⟨absent,unique⟩,disjoint⟩
        refine ⟨unique,?_⟩
        intro i mem
        have diff : i ≠ id := fun eq => absent (eq ▸ mem)
        simpa [put,diff] using disjoint i (List.mem_cons_of_mem _ mem)

theorem accepted (ds : List Decl) (hyps : Nat) :
    («initialize» ds hyps).isSome = true ↔ ds.length ≤ maxBinders ∧ hyps ≤ maxHyps ∧
      (ds.map Prod.fst).Nodup := by
  simp only [«initialize»]
  split
  next big =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at big
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    omega
  next small =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at small
    simp [scan_domain,Nat.le_of_not_gt small.1,Nat.le_of_not_gt small.2]

end NativeProof.MixedDeclarations
