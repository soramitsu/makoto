import DataRankedInvariant

/-! The set of lists of fixed length over a finite alphabet is
    finite. Both word widths and the out-of-bounds defaults are
    available. The syntax check never evaluates the enumeration. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Vectors
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def entries (a : List Image) : Nat → List (List Image)
  | 0 => [[]]
  | n+1 => a.flatMap fun x => (entries a n).map (x :: ·)

def vectors (a : List Image) (n : Nat) := (entries a n).map (Image.node .list)

variable {a : List Image} {n : Nat} {x : Image} {xs : List Image}

theorem entry : xs ∈ entries a n ↔ xs.length = n ∧ ∀ y ∈ xs, y ∈ a := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [entries]
  | succ n ih =>
    cases xs with
    | nil => simp [entries,List.mem_flatMap]
    | cons y ys =>
      simp only [entries,List.mem_flatMap,List.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨_,head,_,tail,rfl,rfl⟩
        obtain ⟨sz,members⟩ := ih.mp tail
        exact ⟨by simp [sz],fun z hz => (List.mem_cons.mp hz).elim (fun h => h.symm ▸ head) (members z)⟩
      · rintro ⟨sz,members⟩
        exact ⟨_,members y List.mem_cons_self,_,ih.mpr
          ⟨by simpa using sz,fun z hz => members z (List.mem_cons_of_mem _ hz)⟩,rfl,rfl⟩

theorem build (sz : xs.length = n) (members : ∀ y ∈ xs, y ∈ a) :
    Image.node .list xs ∈ vectors a n :=
  List.mem_map.mpr ⟨xs,entry.mpr ⟨sz,members⟩,rfl⟩

theorem retrieve (ok : x ∈ vectors a n) (d : Image) (valid : d ∈ a) (i : Int) :
    nth d x.children i ∈ a := by
  obtain ⟨ys,inSet,rfl⟩ := List.mem_map.mp ok
  change nth d ys i ∈ a
  unfold nth
  split
  · cases here : ys[i.toNat]? with
    | none => exact valid
    | some y => exact (entry.mp inSet).2 y (List.mem_of_getElem? here)
  · exact valid

def alphabet (p : Program) := Image.unit :: default p (.Int .U32) :: default p (.Int .U64) ::
  (FiniteChain.words 32 ++ FiniteChain.words 64)

def seed (n : Nat) := Image.node .list (List.replicate n .unit)

theorem available (p : Program) (n : Nat) : seed n ∈ vectors (alphabet p) n := by
  apply build (List.length_replicate ..)
  intro x hit
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hit
  exact List.mem_cons_self

theorem add32 (p : Program) (a b : Int) :
    Image.int (wordMean .AddWrap .U32 a b) ∈ alphabet p := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_append_left _ (FiniteChain.contained 32 _)

theorem add64 (p : Program) (a b : Int) :
    Image.int (wordMean .AddWrap .U64 a b) ∈ alphabet p := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_append_right _ (FiniteChain.contained 64 _)

#print axioms entry
#print axioms build
#print axioms retrieve
#print axioms available
#print axioms add32
#print axioms add64
end Makoto.S1.Raw.Full.Goal.Ranked.Vectors
