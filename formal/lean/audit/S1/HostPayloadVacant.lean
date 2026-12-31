import HostPayloadInventory

/-! An empty contribution alone is insufficient to show a worker
    was joined or a cell reclaimed. Check the slots themselves. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s : SharedHeap.State}
    {read : Tasks.Cell V → List Nat} {a : Tasks.Pool Q V} {refs : List Nat}
    {q : Q} {m : Tasks.Machine Q V F} {root n : Nat}

variable [DecidableEq V] {x y : Tasks.State Q V F}

def Visible : Tasks.State Q V F → Prop
  | .running r => r.cells.Valid (fun _ _ => True)
  | _ => True

theorem remains (before : Visible x) (step : Tasks.Step m x y) : Visible y := by
  cases step with
  | @schedule pool i tag frame _ _ act =>
    generalize m.dispatch frame = action at act
    rw [Visible] at before
    cases act <;> simp only [Visible,Tasks.Pool.resume,Tasks.Pool.replaceCell]
    all_goals first
      | trivial
      | exact before
      | exact before.push trivial
      | exact before.erase _
      | exact before.replace (by assumption) trivial

theorem visible (run : Tasks.Reachable m (Tasks.initial root q) y) : Visible y := by
  induction run with
  | refl => exact Tasks.Table.valid_empty _
  | step _ step ih => exact remains ih step

def vacant (a : Tasks.Pool Q V) : Bool :=
  (List.range a.tasks.next).all (fun i => i == Tasks.mainId || (a.tasks.read i).isNone) &&
  (List.range a.cells.next).all (fun i => (a.cells.read i).isNone)

def Empty (a : Tasks.Pool Q V) :=
  (∀ i, i ≠ Tasks.mainId → a.tasks.read i = none) ∧ (∀ j, a.cells.read j = none)

theorem clean (run : Tasks.Reachable m (Tasks.initial root q) (.running a)) :
    vacant a = true ↔ Empty a := by
  simp only [vacant,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    beq_iff_eq,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨jobs,cells⟩
    constructor
    · intro i other
      cases f : a.tasks.read i with
      | none => rfl
      | some task =>
        have h := (jobs i ((bounded run).2 _ _ f).1.2).resolve_left other
        rw [f] at h
        contradiction
    intro j
    cases f : a.cells.read j with
    | none => rfl
    | some cell =>
      have h := cells j ((visible run).2 _ _ f).1.2
      rw [f] at h
      contradiction
  rintro ⟨jobs,cells⟩
  exact ⟨fun i _ => if eq : i = Tasks.mainId then .inl eq else .inr (jobs i eq),fun j _ => cells j⟩

#print axioms remains
#print axioms visible
#print axioms clean
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
