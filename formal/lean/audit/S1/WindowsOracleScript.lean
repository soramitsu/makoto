import WindowsSchedulePacket

/-! Each task owns a script. A spawn reads an allocation bit and selects
    its continuation by the actual grant, including the live-task limit.
    No script selects a runnable task. -/
namespace Makoto.S1.Cooperative.Network.Draws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Script (V : Type) where
  | done
  | step (a : Answer V) (next : Script V)
  | fork (a : Answer V) (issued denied : Script V)
  deriving Inhabited

abbrev Inputs (V : Type) := Nat → Script V

structure Leaf (C V : Type) where
  state : System C V
  rest : Inputs V
  order : List Nat
  bits : List Bool

structure Choice (V : Type) where
  answer : Answer V
  rest : Inputs V
  bit : Option Bool

variable {C V : Type}

def forks (cur : Raw.Cursor C) (p : Schema.Program) (s : System C V) : Bool :=
  match s.stack s.pool.current.id with
  | none => false
  | some cfg =>
    match command cur p cfg with
    | .spawn _ => true
    | _ => false

def advance (data : Inputs V) (i : Nat) (next : Script V) : Inputs V :=
  fun j => if j = i then next else data j

def choices (cur : Raw.Cursor C) (p : Schema.Program) (s : System C V)
    (data : Inputs V) : List (Choice V) :=
  let i := s.pool.current.id
  if (s.stack i).isNone then [] else
  match forks cur p s, data i with
  | true, .fork a issued denied =>
    let yes := if (liveOthers s.pool).length + 1 < 4096 then issued else denied
    [⟨{a with allocation := true},advance data i yes,some true⟩,
     ⟨{a with allocation := false},advance data i denied,some false⟩]
  | false, .step a next => [⟨a,advance data i next,none⟩]
  | _, _ => []

theorem hideChoices (cur : Raw.Cursor C) (p : Schema.Program) (s : System C V) (data : Inputs V) :
    choices cur p (Explore.hide s) data = choices cur p s data := rfl

theorem sourceChoices (cur : Raw.Cursor C) (p : Schema.Program) (s : System C V) (data : Inputs V) :
    choices Raw.source p (observe cur s) data = choices cur p s data := by
  simp only [choices,forks,observe]
  cases s.stack s.pool.current.id with
  | none => rfl
  | some cfg =>
    simp only [Option.map_some,sameCommand cur p cfg]
    rfl

theorem drawCount {cur : Raw.Cursor C} {p : Schema.Program} {s : System C V} {data : Inputs V}
    {d : Choice V} (mem : d ∈ choices cur p s data) : d.bit.isSome = forks cur p s := by
  unfold choices at mem
  dsimp only at mem
  split at mem
  · contradiction
  cases h : forks cur p s <;> rw [h] at mem <;>
    cases hi : data s.pool.current.id <;> simp [hi] at mem
  · subst d; rfl
  · rcases mem with rfl | rfl <;> rfl

#print axioms hideChoices
#print axioms sourceChoices
#print axioms drawCount
end Makoto.S1.Cooperative.Network.Draws
