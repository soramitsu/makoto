import audit.NativeProof.GoalInventorySource

namespace NativeProof.GoalInventory

/-- Label generation may depend on the item, site, class and all preceding
drafts. Register models the global set of IDs and the successful append.
Its input pairs contain the label and source payload from each iteration. -/
def register [DecidableEq I] (seen : List I) : List (I × G) → Option (List (I × G))
  | [] => some []
  | (i,g) :: more => do
    if requireUnique && i ∈ seen then none else
      let tail ← register (i :: seen) more
      return (i,g) :: tail

theorem registered [DecidableEq I] (pairs result : List (I × G)) (seen : List I)
    (ok : register seen pairs = some result) :
    result = pairs ∧ (pairs.map Prod.fst).Nodup ∧ (∀ i ∈ pairs.map Prod.fst, i ∉ seen) := by
  induction pairs generalizing seen result with
  | nil => simp [register] at ok; simp [ok]
  | cons pair rest ih =>
    obtain ⟨i,g⟩ := pair
    by_cases used : i ∈ seen
    · simp [register, requireUnique, used] at ok
    · cases got : register (i :: seen) rest with
      | none => simp [register, requireUnique, used, got] at ok
      | some tail =>
        have ⟨same, distinct, disjoint⟩ := ih tail (i::seen) got
        have head : i ∉ rest.map Prod.fst := fun h => disjoint i h (by simp)
        simp [register, requireUnique, used, got] at ok
        refine ⟨ok.symm.trans (by rw [same]), List.nodup_cons.mpr ⟨head, distinct⟩, ?_⟩
        intro x member
        rcases List.mem_cons.mp member with eq | inside
        · exact eq ▸ used
        · exact fun h => disjoint x inside (by simp [h])

structure Goal (B H C : Type) where
  binders : List B
  hyps : List H
  claim : C

/-- Ukehi emits the statement and digest for each original ID. The rendering
and digest functions are parameters, so no hash injectivity is required. -/
def emitted (render : List B → List H → C → S) (digest : S → Hash)
    (entries : List (I × Goal B H C)) : List (I × S × Hash) :=
  (obligations entries).map fun (id, g) =>
    let s := render (allBinders g.binders) (hypotheses g.hyps) g.claim
    (id, s, digest s)

theorem emitted_exact (render : List B → List H → C → S) (digest : S → Hash)
    (entries : List (I × Goal B H C)) :
    emitted render digest entries = entries.map (fun (id,g) =>
      let s := render g.binders g.hyps g.claim
      (id,s,digest s)) := rfl

/-- Drafts in an item share one counter per (site, obligation class). The
counter starts over in the next item. Formatting the item, site, class and
ordinal as a string may only cause a collision to be refused. The key orders
the drafts: the declaration, then each site, then the end of the item. -/
structure Draft (C G : Type) where
  key : Nat
  kind : C
  payload : G

/-- `END` in ob_state.mkt. A site is below 2^32 and has its number plus one. -/
def endKey : Nat := 4294967297

def outside (key : Nat) : Prop := key = 0 ∨ key = endKey

instance (key : Nat) : Decidable (outside key) := inferInstanceAs (Decidable (_ ∨ _))

def place (key : Nat) : Option Nat := if outside key then none else some (key - 1)

def bumped [DecidableEq K] (counts : K → Nat) (key : K) (n : Nat) : K → Nat :=
  fun k => if k = key then n else counts k

/-- `close_item` keeps a row of counters for the drafts outside of a site, and
one row for the current site that it clears when the key changes. -/
def number [DecidableEq C] (spell : Option Nat → C → Nat → I) (bump : Nat → Nat) :
    Nat → (C → Nat) → (C → Nat) → List (Draft C G) → List (I × G)
  | _, _, _, [] => []
  | last, decl, site, d :: rest =>
    let site := if d.key = last then site else fun _ => 0
    if outside d.key then
      let n := bump (decl d.kind)
      (spell none d.kind n, d.payload) :: number spell bump d.key (bumped decl d.kind n) site rest
    else
      let n := bump (site d.kind)
      (spell (some (d.key - 1)) d.kind n, d.payload) ::
        number spell bump d.key decl (bumped site d.kind n) rest

/-- One counter for each pair of a site and a class, for the whole item. -/
def counted [DecidableEq C] (spell : Option Nat → C → Nat → I)
    (bump : Nat → Nat) (counts : Option Nat × C → Nat) : List (Draft C G) → List (I × G)
  | [] => []
  | d :: rest =>
    let key := (place d.key, d.kind)
    let n := bump (counts key)
    (spell (place d.key) d.kind n, d.payload) :: counted spell bump (bumped counts key n) rest

private theorem number_agrees [DecidableEq C] (spell : Option Nat → C → Nat → I)
    (bump : Nat → Nat) (ds : List (Draft C G)) (last : Nat) (decl site : C → Nat)
    (counts : Option Nat × C → Nat) (sorted : ds.Pairwise fun a b => a.key ≤ b.key)
    (after : ∀ d ∈ ds, last ≤ d.key) (declared : ∀ c, counts (none, c) = decl c)
    (sited : ∀ s c, s + 1 ≠ endKey → last ≤ s + 1 →
      counts (some s, c) = if s + 1 = last then site c else 0) :
    number spell bump last decl site ds = counted spell bump counts ds := by
  induction ds generalizing last decl site counts with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨least, sorted⟩ := List.pairwise_cons.mp sorted
    have now := after d (by simp)
    by_cases out : outside d.key
    · have none_here : place d.key = none := by simp [place, out]
      simp only [number, counted, out, ↓reduceIte, none_here, declared]
      congr 1
      refine ih _ _ _ _ sorted least (fun c => ?_) (fun s c notEnd low => ?_)
      · by_cases same : c = d.kind <;> simp [bumped, same, declared]
      · have old := sited s c notEnd (Nat.le_trans now low)
        have apart : s + 1 ≠ d.key := by
          rcases out with zero | final
          · omega
          · exact final ▸ notEnd
        have later : s + 1 ≠ last := by omega
        simp [bumped, old, apart, later]
    · have some_here : place d.key = some (d.key - 1) := by simp [place, out]
      have positive : d.key - 1 + 1 = d.key := by
        have : d.key ≠ 0 := fun zero => out (.inl zero)
        omega
      have notEnd : d.key ≠ endKey := fun final => out (.inr final)
      have current : counts (some (d.key - 1), d.kind) =
          (if d.key = last then site else fun _ => 0) d.kind := by
        rw [sited _ _ (by rw [positive]; exact notEnd) (by rw [positive]; exact now), positive]
        split <;> rfl
      simp only [number, counted, out, ↓reduceIte, some_here, current]
      congr 1
      refine ih _ _ _ _ sorted least (fun c => ?_) (fun s c different low => ?_)
      · simp [bumped, declared]
      · by_cases same : s + 1 = d.key
        · have here : s = d.key - 1 := by omega
          subst here
          have old := sited (d.key - 1) c different (by omega)
          rw [positive] at old
          by_cases kind : c = d.kind
          · simp [bumped, kind, positive]
          · simp only [bumped, kind, Prod.mk.injEq, and_false, ↓reduceIte, positive, old]
            split <;> rfl
        · have old := sited s c different (Nat.le_trans now low)
          have apart : s ≠ d.key - 1 := by omega
          have later : s + 1 ≠ last := by omega
          simp [bumped, old, same, apart, later]

theorem numbered_payloads [DecidableEq C] (spell : Option Nat → C → Nat → I)
    (bump : Nat → Nat) (last : Nat) (decl site : C → Nat) (ds : List (Draft C G)) :
    (number spell bump last decl site ds).map Prod.snd = ds.map Draft.payload := by
  induction ds generalizing last decl site with
  | nil => rfl
  | cons d ds ih =>
    simp only [number]
    split <;> simp only [List.map_cons, ih]

/-- The numbers of one item, with the drafts in the order that `le` gives. -/
def numbered [DecidableEq C] (le : Draft C G → Draft C G → Bool)
    (spell : Option Nat → C → Nat → I) (bump : Nat → Nat) (ds : List (Draft C G)) : List (I × G) :=
  number spell bump 0 (fun _ => 0) (fun _ => 0) (drafts (ds.mergeSort le))

def byKey (a b : Draft C G) : Bool := decide (a.key ≤ b.key)

/-- `close_item` inserts each draft behind the drafts whose key is not greater.
In this order its two rows give the ordinals of one counter per site and class. -/
theorem numbered_by_site [DecidableEq C] (spell : Option Nat → C → Nat → I) (bump : Nat → Nat)
    (ds : List (Draft C G)) :
    numbered byKey spell bump ds = counted spell bump (fun _ => 0) (ds.mergeSort byKey) := by
  have sorted : (ds.mergeSort byKey).Pairwise fun a b => a.key ≤ b.key := by
    have := List.pairwise_mergeSort (le := byKey)
      (fun a b c ab bc => by
        simp only [byKey, decide_eq_true_eq] at ab bc ⊢
        exact Nat.le_trans ab bc)
      (fun a b => by
        simp only [byKey, Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total _ _) ds
    simpa [byKey] using this
  exact number_agrees spell bump _ 0 _ _ _ sorted (fun _ _ => Nat.zero_le _) (fun _ => rfl)
    (fun _ _ _ _ => by split <;> rfl)

/-- The items of a program. `fill` visits each list in its own loop. -/
structure Program (D : Type) where
  types : List D
  specs : List D
  lemmas : List D
  functions : List D
  examples : List D

def Program.all (p : Program D) : List D :=
  p.types ++ p.specs ++ p.lemmas ++ p.functions ++ p.examples

def Program.visited (p : Program D) : List D :=
  GoalInventory.types p.types ++ GoalInventory.specs p.specs ++ GoalInventory.lemmas p.lemmas ++
    GoalInventory.functions p.functions ++ GoalInventory.examples p.examples

theorem every_item (p : Program D) : p.visited = p.all := rfl

def labels [DecidableEq C] (le : Draft C G → Draft C G → Bool)
    (spell : Name → Option Nat → C → Nat → I) (bump : Nat → Nat)
    (decls : Program (Name × List (Draft C G))) :=
  decls.visited.flatMap fun (name, ds) => numbered le (spell name) bump ds

theorem labels_complete [DecidableEq C] (le : Draft C G → Draft C G → Bool)
    (spell : Name → Option Nat → C → Nat → I) (bump : Nat → Nat)
    (decls : Program (Name × List (Draft C G))) :
    ((labels le spell bump decls).map Prod.snd).Perm (decls.all.flatMap fun d => d.2.map Draft.payload) := by
  unfold labels
  rw [every_item]
  induction decls.all with
  | nil => exact .nil
  | cons decl ds ih =>
    rcases decl with ⟨name,ds0⟩
    simp only [List.flatMap_cons, List.map_append, numbered, numbered_payloads]
    exact ((List.mergeSort_perm ds0 le).map Draft.payload).append ih

/-- End-to-end projection from per-item drafts. No assumption on the
identifiers assigned to an input list is required. The result even holds if
the host's bounded ordinal increment wraps, provided registration succeeds. -/
theorem enumerated [DecidableEq C] [DecidableEq I] (le : Draft C (Goal B H T) → Draft C (Goal B H T) → Bool)
    (spell : Name → Option Nat → C → Nat → I) (bump : Nat → Nat)
    (decls : Program (Name × List (Draft C (Goal B H T))))
    (result : List (I × Goal B H T)) (ok : register [] (labels le spell bump decls) = some result)
    (render : List B → List H → T → S) (digest : S → Hash) :
    (result.map Prod.snd).Perm (decls.all.flatMap fun d => d.2.map Draft.payload) ∧
    (result.map Prod.fst).Nodup ∧
    emitted render digest result = result.map (fun (id,g) =>
      let text := render g.binders g.hyps g.claim
      (id,text,digest text)) := by
  obtain ⟨same, unique, _⟩ := registered _ _ _ ok
  subst result
  exact ⟨labels_complete _ _ _ _, unique, emitted_exact _ _ _⟩

end NativeProof.GoalInventory
