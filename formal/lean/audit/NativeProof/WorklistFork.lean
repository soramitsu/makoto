import audit.NativeProof.Worklist

namespace NativeProof.Worklist

/-- A split puts the case with the opposite value of the first operand on
the stack and continues with the other one. The expansion splits only while
that operand is unknown. An observed 0 says that a known operand causes no
split. The case then continues as it is, here in both copies. -/
def forkValues (old : Option Bool) (first : Bool) : Option Bool × Option Bool :=
  let packed := forks.getD (2 * digit old + (if first then 1 else 0)) 0
  if packed = 0 then (old, old) else (undigit (packed % 3), undigit (packed / 3))

/-- A known operand never splits, whatever the kind of the gate. -/
theorem known_never_splits (v first : Bool) :
    forks.getD (2 * digit (some v) + (if first then 1 else 0)) 0 = 0 := by
  cases v <;> cases first <;> decide

/-- A split on an unknown operand has one case for each of its values. -/
theorem fork_covers (first v : Bool) :
    (forkValues none first).1 = some v ∨ (forkValues none first).2 = some v := by
  cases first <;> cases v <;> decide

private theorem fork_values (old : Option Bool) (first v : Bool) (h : allowed old v = true) :
    allowed (forkValues old first).1 v = true ∨ allowed (forkValues old first).2 v = true := by
  cases old with
  | none => cases first <;> cases v <;> decide
  | some x => cases x <;> cases first <;> cases v <;> first | decide | contradiction

theorem duplicated_fork_loses_model :
    allowed none true = true ∧ allowed (undigit (duplicatedFork % 3)) true = false ∧
      allowed (undigit (duplicatedFork / 3)) true = false := by decide

def write [DecidableEq α] (s : Known α) (id : α) (value : Option Bool) : Known α :=
  fun k => if k = id then value else s k

private theorem honest_write [DecidableEq α] (s : Known α) (m : α → Bool) (id : α)
    (v : Option Bool) (h : Agrees s m) (ok : allowed v (m id) = true) : Agrees (write s id v) m := by
  intro k
  by_cases same : k = id
  · subst k
    simpa [write] using ok
  · simpa [write, same] using h k

/-- A finite expansion schedule. Each fork uses its recorded orientation.
An early stop can be represented by a terminal node at any depth. -/
inductive Schedule (α : Type) where
  | emit
  | visit (gate : Gate α) (next : Schedule α)
  | fork (id : α) (first : Bool) (one other : Schedule α)

def Leaves [DecidableEq α] : Schedule α → Known α → List (Known α)
  | .emit, s => [s]
  | .visit g k, s => ((step s g).map (Leaves k)).getD []
  | .fork id first l r, s =>
    let pair := forkValues (s id) first
    Leaves l (write s id pair.1) ++ Leaves r (write s id pair.2)

def CorrectGates (m : α → Bool) : Schedule α → Prop
  | .emit => True
  | .visit g t => Models m g ∧ CorrectGates m t
  | .fork _ _ a b => CorrectGates m a ∧ CorrectGates m b

/-- For any identifier type, any finite sequence of local visits and forks,
and any satisfying model, at least one emitted intermediate state agrees with it.
The schedule can repeat nodes, alias port IDs, or stop at a prefix. -/
theorem leaves_cover [DecidableEq α] (s : Known α) (m : α → Bool) (t : Schedule α)
    (hs : Agrees s m) (valid : CorrectGates m t) : ∃ out ∈ Leaves t s, Agrees out m := by
  induction t generalizing s with
  | emit => exact ⟨s, by simp [Leaves], hs⟩
  | visit g t ih =>
    obtain ⟨next, ok, honest⟩ := step_sound s m g hs valid.1
    simpa [Leaves, ok] using ih next honest valid.2
  | fork id first l r ihl ihr =>
    rcases fork_values (s id) first (m id) (hs id) with hl | hr
    · obtain ⟨out, member, truthful⟩ := ihl _ (honest_write s m id _ hs hl) valid.1
      exact ⟨out, List.mem_append_left _ member, truthful⟩
    · obtain ⟨out, member, truthful⟩ := ihr _ (honest_write s m id _ hs hr) valid.2
      exact ⟨out, List.mem_append_right _ member, truthful⟩

end NativeProof.Worklist
