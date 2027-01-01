import Std
import audit.NativeProof.WorklistTable

/-! Whole-graph soundness of repeated calls to the two gate functions of the
branch expansion, given their local transfer table. The audit runs copies of
np_expand.mkt on each state of a gate and its operands. The text of both
functions is reviewed. They read the known values of the gate and its two
operands and write one of them, the changed queue and the split queue.
The proof is independent of scheduling and permits every port alias pattern. -/
namespace NativeProof.Worklist

inductive Slot where | root | left | right deriving DecidableEq
inductive Op where | leaf | atom | neg | conj | disj | iff deriving DecidableEq
inductive Alias where | all | rootLeft | rootRight | children | distinct deriving DecidableEq

structure Triple (α : Type) where
  root : α
  left : α
  right : α
  deriving DecidableEq

def Triple.get (t : Triple α) : Slot → α
  | .root => t.root | .left => t.left | .right => t.right

def Triple.map (f : α → β) (t : Triple α) : Triple β := ⟨f t.root, f t.left, f t.right⟩

def Alias.port (a : Alias) (s : Slot) : Slot :=
  match s with
  | .root => .root
  | .left => match a with | .all | .rootLeft => .root | _ => .left
  | .right => match a with | .all | .rootRight => .root | .children => .left | _ => .right

def aliases [DecidableEq α] (t : Triple α) : Alias :=
  if t.root = t.left then (if t.root = t.right then .all else .rootLeft)
  else if t.root = t.right then .rootRight else if t.left = t.right then .children else .distinct

/-- The same equality pattern is used by both indices of every actual lookup
or assignment, even when the operand IDs coincide with each other or the gate. -/
theorem alias_exact [DecidableEq α] (t : Triple α) (p q : Slot) :
    (aliases t).port p = (aliases t).port q ↔ t.get p = t.get q := by
  unfold aliases
  split <;> split
  all_goals try split
  all_goals cases p <;> cases q <;> simp_all [Alias.port, Triple.get, eq_comm]

theorem port_value [DecidableEq α] (t : Triple α) (p : Slot) :
    t.get ((aliases t).port p) = t.get p := by
  unfold aliases
  split <;> split
  all_goals try split
  all_goals cases p <;> simp_all [Alias.port, Triple.get]

def digit : Option Bool → Nat | none => 0 | some false => 1 | some true => 2

def undigit : Nat → Option Bool | 1 => some false | 2 => some true | _ => none

def pack (s : Triple (Option Bool)) : Nat := digit s.root + 3 * digit s.left + 9 * digit s.right

def unpack (n : Nat) : Triple (Option Bool) :=
  ⟨undigit (n % 3), undigit (n / 3 % 3), undigit (n / 9 % 3)⟩

def transfer (op : Op) (a : Alias) (s : Triple (Option Bool)) : Nat :=
  (transfers[op.ctorIdx * 5 + a.ctorIdx]!).getD (pack s) 0

def allowed (p : Option Bool) (v : Bool) : Bool := p.isNone || p == some v

def compatible (s : Triple (Option Bool)) (m : Triple Bool) : Bool :=
  allowed s.root m.root && allowed s.left m.left && allowed s.right m.right

def relation (op : Op) (v x y : Bool) : Bool :=
  match op with
  | .leaf | .atom => true | .neg => v == !x | .conj => v == (x && y)
  | .disj => v == (x || y) | .iff => v == (x == y)

def verifies (op : Op) (a : Alias) (s : Triple (Option Bool)) (m : Triple Bool) : Bool :=
  let next := transfer op a s
  !(compatible s m && relation op m.root (m.get (a.port .left)) (m.get (a.port .right))) ||
    (next != 0 && compatible (unpack (next - 1)) m)

private def triples (items : List α) : List (Triple α) :=
  items.flatMap fun x => items.flatMap fun y => items.map fun z => ⟨x, y, z⟩

private theorem mem_triples (t : Triple α) (items : List α) (h : ∀ x, x ∈ items) : t ∈ triples items := by
  rcases t with ⟨x, y, z⟩
  simp [triples, List.mem_flatMap, h]

private def kinds : List Op := [.leaf, .atom, .neg, .conj, .disj, .iff]
private def shapes : List Alias := [.all, .rootLeft, .rootRight, .children, .distinct]
private def states : List (Option Bool) := [none, some false, some true]
private def bits : List Bool := [false, true]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : kinds.all (fun op => shapes.all (fun a => (triples states).all
    (fun s => (triples bits).all (fun m => verifies op a s m)))) = true := by decide

private theorem local_sound (op : Op) (a : Alias) (s : Triple (Option Bool)) (m : Triple Bool) :
    verifies op a s m = true := by
  have h := checked
  simp only [List.all_eq_true] at h
  apply h op (by cases op <;> decide) a (by cases a <;> decide) s (mem_triples _ _ ?_) m (mem_triples _ _ ?_)
  · intro x; cases x with
    | none => decide
    | some x => cases x <;> decide
  · intro x; cases x <;> decide

/-- A discarded honest model for each of the two source mutants. These use
observed outputs from flipping the negation and equality operators in a copy. -/
theorem flipped_negation_loses_model :
    let m : Triple Bool := ⟨true, false, false⟩
    compatible (unpack 2) m = true ∧ relation .neg m.root m.left m.right = true ∧
      flippedNegation ≠ 0 ∧ compatible (unpack (flippedNegation - 1)) m = false := by decide

theorem flipped_equivalence_loses_model :
    let m : Triple Bool := ⟨true, false, false⟩
    compatible (unpack 12) m = true ∧ relation .iff m.root m.left m.right = true ∧
      flippedEquivalence ≠ 0 ∧ compatible (unpack (flippedEquivalence - 1)) m = false := by decide

abbrev Known (α : Type) := α → Option Bool
def Agrees (s : Known α) (m : α → Bool) : Prop := ∀ i, allowed (s i) (m i) = true

structure Gate (α : Type) where
  op : Op
  ids : Triple α

def Models (m : α → Bool) (g : Gate α) : Prop :=
  relation g.op (m g.ids.root) (m g.ids.left) (m g.ids.right) = true

def step [DecidableEq α] (s : Known α) (g : Gate α) : Option (Known α) :=
  let out := transfer g.op (aliases g.ids) (g.ids.map s)
  if out = 0 then none else
    let new := unpack (out - 1)
    some fun i => if i = g.ids.root then new.root else if i = g.ids.left then new.left
      else if i = g.ids.right then new.right else s i

private theorem map_get (f : α → β) (v : Triple α) (p : Slot) :
    (v.map f).get p = f (v.get p) := by cases p <;> rfl

/-- Every global valuation that satisfied its initial requirements and this
gate survives the observed transfer, including updates through aliased ports. -/
theorem step_sound [DecidableEq α] (s : Known α) (m : α → Bool) (g : Gate α)
    (hs : Agrees s m) (hg : Models m g) : ∃ t, step s g = some t ∧ Agrees t m := by
  have view := local_sound g.op (aliases g.ids) (g.ids.map s) (g.ids.map m)
  simp only [verifies, map_get, port_value] at view
  have agreement : compatible (g.ids.map s) (g.ids.map m) = true := by
    simp only [compatible, Triple.map, Bool.and_eq_true]
    exact ⟨⟨hs _, hs _⟩, hs _⟩
  rw [agreement] at view
  change relation g.op (m g.ids.root) (m g.ids.left) (m g.ids.right) = true at hg
  change (!(true && relation g.op (m g.ids.root) (m g.ids.left) (m g.ids.right)) ||
    transfer g.op (aliases g.ids) (g.ids.map s) != 0 &&
      compatible (unpack (transfer g.op (aliases g.ids) (g.ids.map s) - 1)) (g.ids.map m)) = true at view
  simp [hg] at view
  obtain ⟨accepted, compatibleView⟩ := view
  unfold step
  rw [if_neg accepted]
  refine ⟨_, rfl, ?_⟩
  simp only [compatible, Bool.and_eq_true, Triple.map] at compatibleView
  intro i
  dsimp only
  split <;> rename_i h
  · subst i; exact compatibleView.1.1
  split <;> rename_i h
  · subst i; exact compatibleView.1.2
  split <;> rename_i h
  · subst i; exact compatibleView.2
  exact hs i

def run [DecidableEq α] (s : Known α) : List (Gate α) → Option (Known α)
  | [] => some s
  | g :: tail => (step s g).bind (fun next => run next tail)

/-- Arbitrary schedules of arbitrary length preserve every satisfying model,
regardless of repeated gates, shared operands or pre-existing requirements. -/
theorem run_sound [DecidableEq α] (s : Known α) (m : α → Bool) (todo : List (Gate α))
    (hs : Agrees s m) (hg : ∀ g ∈ todo, Models m g) : ∃ t, run s todo = some t ∧ Agrees t m := by
  induction todo generalizing s with
  | nil => exact ⟨_, rfl, hs⟩
  | cons g tail ih =>
    obtain ⟨next, accepted, honest⟩ := step_sound s m g hs (hg g (by simp))
    obtain ⟨t, hr, ht⟩ := ih next honest (fun g h => hg g (by simp [h]))
    exact ⟨t, by simp [run, accepted, hr], ht⟩

end NativeProof.Worklist
