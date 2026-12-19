import LinearSlots
import Instructions
import FlowExec

/-! Relate the payload store to the concrete owner slots. The word
store may retain historical values. None of those stale bits constitute
a live Box after a transfer. -/
namespace Makoto.S1.Linear
open Bridge

def project (xs : Live) (s : State) : Frame := fun i =>
  if i ∈ xs then (s i).map boxed else none

def Ready (xs : Live) (s : State) := ∀ i ∈ xs, ∃ v, s i = some v

variable {s : State} {xs ys : Live} {i j : Nat} {x : Int}
    {is : List Nat} {dst : Option Nat}

theorem project_owns (ok : Ready xs s) : Owns xs (project xs s) := by
  intro i
  constructor
  · intro m
    obtain ⟨v,h⟩ := ok i m
    exact ⟨v,by simp [project,m,h]⟩
  · intro off
    simp [project,off]

theorem project_clear : setSlot (project xs s) i none = project (clear xs i) s := by
  funext j
  by_cases eq : j = i <;> simp [project,setSlot,clear_mem,eq]

theorem project_put : setSlot (project xs s) i (some (boxed x)) =
    project (i :: xs) (Bridge.set s i x) := by
  funext j
  by_cases eq : j = i <;> simp [project,setSlot,Bridge.set,eq]

theorem drop_value (live : i ∈ xs) (hit : s i = some x) :
    dropPlace (project xs s) ⟨i,[]⟩ = some (project (clear xs i) s) := by
  rw [← project_clear]
  exact (remove_live (x := x) (by simp [project,live,hit])).2.1

theorem unbox_value (site : Site) (live : i ∈ xs) (hit : s i = some x) :
    Makoto.S1.eval site (project xs s) (.unbox (.move i)) =
      .ok (.num .u32 x,project (clear xs i) s) := by
  have move := (remove_live (s := project xs s) (i := i) (x := x) (by simp [project,live,hit])).1
  rw [Makoto.S1.eval,move,project_clear]
  rfl

theorem move_value {result : Int} (live : i ∈ xs) (hit : s i = some x) (vacant : j ∉ xs) :
    applyAction (project xs s) result (.move i j) =
      some (project (j :: clear xs i) (Bridge.set s j x)) := by
  have move := (remove_live (s := project xs s) (i := i) (x := x) (by simp [project,live,hit])).1
  have off : project (clear xs i) s j = none := by simp [project,clear_mem,vacant]
  rw [← project_put]
  simp [applyAction,move,project_clear,install,off]

theorem consume_value (ok : consume is xs = some ys) (ready : Ready xs s) :
    operands (project xs s) (is.map Operand.move) =
      some (is.map (fun i => boxed ((s i).getD 0)),project ys s) := by
  induction is generalizing xs with
  | nil => cases ok; rfl
  | cons i is ih =>
    rw [consume] at ok
    split at ok
    case isFalse => contradiction
    rename_i live
    obtain ⟨x,hit⟩ := ready i live
    have move := (remove_live (s := project xs s) (i := i) (x := x)
      (by simp [project,live,hit])).1
    have rest := ih ok (fun j m => ready j (clear_mem.mp m).1)
    simp [operands,move,project_clear,rest,hit]

theorem call_value (ok : transfer (.send is dst) xs = some ys) (ready : Ready xs s) (v : Int) :
    applyAction (project xs s) v (.send is dst) =
      some (project ys (match dst with | some d => Bridge.set s d v | none => s)) := by
  obtain ⟨zs,take,write⟩ := Option.bind_eq_some_iff.mp ok
  rw [applyAction,consume_value take ready]
  cases dst with
  | none => cases write; rfl
  | some d =>
    rw [put] at write
    split at write
    case isTrue => contradiction
    rename_i off
    cases write
    change install (project zs s) (some d) (boxed v) =
      some (project (d :: zs) (Bridge.set s d v))
    rw [← project_put]
    simp [install,project,off]

end Makoto.S1.Linear
