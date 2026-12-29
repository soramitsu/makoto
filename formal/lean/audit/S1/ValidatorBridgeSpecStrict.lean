import ValidatorBridgeStack

/-! The last two E0910 checks reject self-dependencies before testing
    cycles between different vertices. Express both steps by a single
    strict order over all the dependencies of the declarations. -/
namespace Makoto.S1.ValidatorBridge.Strict
set_option autoImplicit false

def noSelf (g : Graph) : Bool := g.zipIdx.all fun (js,i) => !js.contains i

def check (g : Graph) : Bool := noSelf g && (traverse g).isSome

def Ranked (g : Graph) (level : Nat → Nat) : Prop :=
  ∀ (i : Nat) js, g[i]? = some js → ∀ j ∈ js, level j < level i

theorem noSelf_iff {g : Graph} : noSelf g = true ↔ ∀ (i : Nat) js, g[i]? = some js → i ∉ js := by
  simp only [noSelf,List.all_eq_true]
  constructor
  · intro good i js hit
    simpa using good (js,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  · rintro ok ⟨js,i⟩ hit
    simpa using ok _ _ (List.mk_mem_zipIdx_iff_getElem?.mp hit)

theorem stack_iff {g : Graph} : check g = true ↔
    (∀ (i : Nat) js, g[i]? = some js → i ∉ js) ∧ Stack.Run g (Stack.start g) .success := by
  rw [check,Bool.and_eq_true,noSelf_iff,Stack.success_iff]

theorem check_iff {g : Graph} : check g = true ↔ ∃ level, Ranked g level := by
  rw [check,Bool.and_eq_true,noSelf_iff,order_iff]
  constructor
  · rintro ⟨self,level,lt⟩
    refine ⟨level,?_⟩
    intro i js row j edge
    have ne : j ≠ i := by rintro rfl; exact self _ _ row edge
    exact lt i (List.getElem?_eq_some_iff.mp row).choose j (by simp [outgoing,List.getD,row,edge,ne])
  · rintro ⟨level,lt⟩
    constructor
    · intro i js row hit
      exact (Nat.lt_irrefl _ (lt i js row i hit))
    · refine ⟨level,?_⟩
      intro i inside j hit
      have row := List.getElem?_eq_getElem inside
      apply lt i _ row j
      simpa [outgoing,List.getD,row] using (List.mem_filter.mp hit).1

variable {α : Type}

def table (items : List α) (row : Nat → α → List Nat) : Graph :=
  items.zipIdx.map fun (x,i) => row i x

def Decreases (items : List α) (depends : Nat → α → Nat → Prop) (level : Nat → Nat) : Prop :=
  ∀ i x, items[i]? = some x → ∀ j, depends i x j → level j < level i

theorem exact (items : List α) (row : Nat → α → List Nat)
    (depends : Nat → α → Nat → Prop) (agree : ∀ i x j, j ∈ row i x ↔ depends i x j) :
    check (table items row) = true ↔ ∃ level, Decreases items depends level := by
  rw [check_iff]
  have atSlot (i : Nat) : (table items row)[i]? = (items[i]?).map (row i) := by
    simp only [table,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
    cases items[i]? <;> rfl
  constructor
  · rintro ⟨level,lt⟩
    exact ⟨level,fun i x slot j hit =>
      lt i _ (by simp [atSlot,slot]) j ((agree _ _ _).mpr hit)⟩
  · rintro ⟨level,lt⟩
    refine ⟨level,?_⟩
    intro i js slot j hit
    rw [atSlot] at slot
    obtain ⟨x,read,rfl⟩ := Option.map_eq_some_iff.mp slot
    exact lt i x read j ((agree _ _ _).mp hit)

#print axioms stack_iff
#print axioms check_iff
#print axioms exact
end Makoto.S1.ValidatorBridge.Strict
