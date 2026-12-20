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
ordinal as a string may only cause a collision to be refused. -/
structure Draft (C G : Type) where
  site : Option Nat
  kind : C
  payload : G

def number [DecidableEq C] (spell : Option Nat → C → Nat → I)
    (bump : Nat → Nat) (counts : Option Nat × C → Nat) : List (Draft C G) → List (I × G)
  | [] => []
  | d :: rest =>
    let key := (d.site, d.kind)
    let n := bump (counts key)
    (spell d.site d.kind n, d.payload) ::
      number spell bump (fun k => if k = key then n else counts k) rest

theorem numbered_payloads [DecidableEq C] (spell : Option Nat → C → Nat → I)
    (bump : Nat → Nat) (counts : Option Nat × C → Nat) (ds : List (Draft C G)) :
    (number spell bump counts ds).map Prod.snd = ds.map Draft.payload := by
  induction ds generalizing counts with
  | nil => rfl
  | cons d ds ih => simp only [number, List.map_cons, ih]

def labels [DecidableEq C] (le : Draft C G → Draft C G → Bool)
    (spell : Name → Option Nat → C → Nat → I) (bump : Nat → Nat)
    (decls : List (Name × List (Draft C G))) :=
  (items decls).flatMap fun (name, ds) => number (spell name) bump (fun _ => 0) (drafts (ds.mergeSort le))

theorem labels_complete [DecidableEq C] (le : Draft C G → Draft C G → Bool)
    (spell : Name → Option Nat → C → Nat → I) (bump : Nat → Nat) (decls : List (Name × List (Draft C G))) :
    ((labels le spell bump decls).map Prod.snd).Perm (decls.flatMap fun d => d.2.map Draft.payload) := by
  induction decls with
  | nil => exact .nil
  | cons decl ds ih =>
    rcases decl with ⟨name,ds0⟩
    change ((number (spell name) bump (fun _ => 0) (ds0.mergeSort le) ++ labels le spell bump ds).map _).Perm _
    rw [List.map_append, numbered_payloads]
    exact ((List.mergeSort_perm ds0 le).map Draft.payload).append ih

/-- End-to-end projection from per-item drafts. No assumption on the
identifiers assigned to an input list is required. The result even holds if
the host's bounded ordinal increment wraps, provided registration succeeds. -/
theorem enumerated [DecidableEq C] [DecidableEq I] (le : Draft C (Goal B H T) → Draft C (Goal B H T) → Bool)
    (spell : Name → Option Nat → C → Nat → I) (bump : Nat → Nat)
    (decls : List (Name × List (Draft C (Goal B H T))))
    (result : List (I × Goal B H T)) (ok : register [] (labels le spell bump decls) = some result)
    (render : List B → List H → T → S) (digest : S → Hash) :
    (result.map Prod.snd).Perm (decls.flatMap fun d => d.2.map Draft.payload) ∧
    (result.map Prod.fst).Nodup ∧
    emitted render digest result = result.map (fun (id,g) =>
      let text := render g.binders g.hyps g.claim
      (id,text,digest text)) := by
  obtain ⟨same, unique, _⟩ := registered _ _ _ ok
  subst result
  exact ⟨labels_complete _ _ _ _, unique, emitted_exact _ _ _⟩

end NativeProof.GoalInventory
