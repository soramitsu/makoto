import WriteTrace

namespace Windows

theorem load_prepend (p : Image) (cfg : Scenario) (s : State) (addr : Val) (size : Nat)
    (out : List Nat) (calls : Nat) :
    load {p with scenario := cfg} (s.prepend out calls) addr size = load p s addr size := by
  cases addr <;> rfl

private theorem eval_prepend (p : Image) (cfg : Scenario) (s : State) (a : Expr)
    (out : List Nat) (calls : Nat) :
    eval {p with scenario := cfg} (s.prepend out calls) a = eval p s a := by
  induction a <;> simp only [eval, load_prepend, *] <;> rfl

private theorem store_prepend (p : Image) (cfg : Scenario) (s : State) (addr : Val)
    (size : Nat) (v : Val) (out : List Nat) (calls : Nat) :
    store {p with scenario := cfg} (s.prepend out calls) addr size v =
      (store p s addr size v).map (fun t => t.prepend out calls) := by
  cases addr <;> try rfl
  all_goals
    simp only [store, Option.bind_eq_bind, Option.pure_def, Option.map_bind, Function.comp_def,
      Option.map_some]
    try rfl
  -- Only the global error flag store inspects the image's stream selector.
  split
  · simp only [Option.map_bind, Function.comp_def]
    apply Option.bind_congr
    intro _ _
    apply Option.bind_congr
    intro selector _
    cases selector <;> simp only [Option.map_bind, Function.comp_def,
      Option.map_some, Option.map_none] <;> rfl
  · rfl

-- Lift a change of accumulator through the instruction's effect loop.
-- Both early termination and failure must agree at every step.
private def mapStep {α : Type} (f : α → α) : ForInStep α → ForInStep α
  | .yield x => .yield (f x)
  | .done x => .done (f x)

private theorem forIn_offset {α β : Type} {es : List α} {initial : β}
    {body shifted : α → β → Option (ForInStep β)} (f : β → β)
    (move : ∀ e r, shifted e (f r) = (body e r).map (mapStep f)) :
    forIn es (f initial) shifted = (forIn es initial body).map f := by
  induction es generalizing initial with
  | nil => rfl
  | cons e es ih =>
    simp only [List.forIn_cons, move, Option.bind_eq_bind, Option.map_bind, Option.bind_map]
    apply Option.bind_congr
    intro step _
    cases step with
    | done => rfl
    | yield x => exact ih

private theorem bind_forIn_offset {α β γ : Type} {es : List α} {initial : β}
    {body shifted : α → β → Option (ForInStep β)} {finish finish' : β → Option γ}
    (f : β → β) (g : γ → γ)
    (move : ∀ e r, shifted e (f r) = (body e r).map (mapStep f))
    (last : ∀ r, finish' (f r) = (finish r).map g) :
    (forIn es (f initial) shifted >>= finish') = (forIn es initial body >>= finish).map g := by
  rw [forIn_offset f move, Option.bind_eq_bind, Option.bind_map, Option.map_bind]
  exact Option.bind_congr (fun r _ => last r)

theorem execute_prepend (p : Image) (cfg : Scenario) (s t : State) (i : Insn)
    (out : List Nat) (calls : Nat) (ok : execute p s i = some t) :
    execute {p with scenario := cfg} (s.prepend out calls) i = some (t.prepend out calls) := by
  suffices eq : execute {p with scenario := cfg} (s.prepend out calls) i =
      (execute p s i).map (fun r => r.prepend out calls) by
    rw [eq, ok]
    rfl
  unfold execute
  -- The loop tracks the lowest stack address and the state after each
  -- effect. Only the latter gets the prefix. Operands use the original s.
  refine bind_forIn_offset (es := i.effects) (initial := ⟨p.limit, {s with pc := .image i.next}⟩)
    (fun r : MProd Nat State => ⟨r.fst, r.snd.prepend out calls⟩)
    (fun r : State => r.prepend out calls) ?_ ?_
  · intro e r
    cases e <;> simp only [eval_prepend, Option.bind_eq_bind, Option.pure_def, Option.map_bind,
      Function.comp_def, Option.map_some, Option.bind_some]
    all_goals try rfl
    apply Option.bind_congr
    intro target _
    cases target <;> simp only [store_prepend, Option.map_bind, Option.bind_map, Function.comp_def,
      Option.map_some] <;> rfl
  · intro r
    simp only [Option.bind_eq_bind, Option.pure_def, Option.map_bind, Function.comp_def, Option.map_some]
    rfl

end Windows
