import audit.NativeProof.InitialCaseSource
import audit.NativeProof.ScalarConstruction

namespace NativeProof.InitialCase
open ScalarNodes Worklist

/-- The list of parent-vector slots appended to while visiting one formula. -/
def links (parent : Nat) : Node A → List Nat
  | .literal _ | .atom _ => []
  | .neg a => [if unaryChild then a else parent]
  | .binary _ a b =>
    a :: (if (if distinctChild then a != b else a == b) then [if secondChild then b else a] else [])

theorem linked (parent child : Nat) (n : Node A) :
    child ∈ links parent n ↔ child ∈ refs n := by
  cases n with
  | literal | atom | neg => simp [links, refs, unaryChild]
  | binary op a b =>
    by_cases h : a = b <;> simp [links, refs, distinctChild, secondChild, h]

theorem links_once (parent : Nat) (n : Node A) : (links parent n).Nodup := by
  cases n with
  | literal | atom | neg => simp [links]
  | binary op a b =>
    by_cases h : a = b <;> simp [links, distinctChild, secondChild, h]

/-- Observing one parent vector through all appends in formula-index order. -/
def parents (g : List (Node A)) (child : Nat) : List Nat :=
  g.zipIdx.flatMap fun (n, k) => ((links k n).filter (· == child)).map fun _ => k

theorem parent_iff (g : List (Node A)) (parent child : Nat) :
    parent ∈ parents g child ↔ ∃ n, g[parent]? = some n ∧ child ∈ refs n := by
  constructor
  · intro h
    obtain ⟨⟨n, k⟩, atNode, included⟩ := List.mem_flatMap.mp h
    obtain ⟨c, kept, eq⟩ := List.mem_map.mp included
    obtain ⟨edge, same⟩ := List.mem_filter.mp kept
    subst parent
    have hc : c = child := beq_iff_eq.mp same
    subst c
    exact ⟨n, List.mk_mem_zipIdx_iff_getElem?.mp atNode, (linked _ _ _).mp edge⟩
  · rintro ⟨n, atNode, edge⟩
    exact List.mem_flatMap.mpr ⟨(n,parent), List.mk_mem_zipIdx_iff_getElem?.mpr atNode,
      List.mem_map.mpr ⟨child, List.mem_filter.mpr ⟨(linked _ _ _).mpr edge, by simp⟩, rfl⟩⟩

def constants (g : List (Node A)) : List (Nat × Bool) :=
  g.zipIdx.filterMap fun (n,i) => match n with
    | .literal b => some (i, if constantPolarity then b else !b)
    | _ => none

theorem constants_agree (g : List (Node A)) (sem : A → Bool) (m : Nat → Bool)
    (model : valid sem m g) (i : Nat) (b : Bool) (atRoot : (i,b) ∈ constants g) : m i = b := by
  obtain ⟨⟨node,k⟩, atNode, found⟩ := List.mem_filterMap.mp atRoot
  have hn := model k node (List.mk_mem_zipIdx_iff_getElem?.mp atNode)
  cases node with
  | literal v => cases found; simpa [meaning, constantPolarity] using hn
  | atom | neg | binary => cases found

def pending : List (Nat × Bool) → Known Nat → Option (Known Nat)
  | [], s => some s
  | (i,b)::rest, s =>
    match Prefix.seedRoots [(i,b)] s with
    | some t => if rejectConflict then pending rest t else none
    | none => if rejectConflict then none else pending rest s

theorem pending_eq (rs : List (Nat × Bool)) (s : Known Nat) :
    pending rs s = Prefix.seedRoots rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨i,b⟩ := r
    cases atId : s i with
    | none => simp [pending, Prefix.seedRoots, atId, rejectConflict, ih]
    | some p => by_cases h : p = b <;> simp [pending, Prefix.seedRoots, atId, rejectConflict, h, ih]

def initialState (g : List (Node A)) (rs : List (Nat × Bool)) : Option (Known Nat) := do
  let seeded ← Prefix.seedRoots (constants g) (fun _ => if startsUnknown then none else some false)
  pending rs seeded

theorem survives (g : List (Node A)) (sem : A → Bool) (m : Nat → Bool)
    (rs : List (Nat × Bool)) (model : valid sem m g)
    (roots : ∀ i b, (i,b) ∈ rs → m i = b) :
    ∃ s, initialState g rs = some s ∧ Agrees s m := by
  obtain ⟨s, assigned, hs⟩ := Prefix.seedRoots_agrees (constants g) (fun _ => none) m
    (by simp [Agrees, allowed]) (constants_agree g sem m model)
  obtain ⟨t, done, ht⟩ := Prefix.seedRoots_agrees rs s m hs roots
  exact ⟨t, by simp [initialState, startsUnknown, assigned, pending_eq, done], ht⟩

end NativeProof.InitialCase
