import HostScheduleGrowth

/-! Match the ordinary resume, denied fork and granted fork rules.
    The child entry and its stack come from the scanned program. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

variable [DecidableEq V]

def Follows (m : Model C V) (t : Table C V) (i : Nat)
    (act : Action C V) (z : System C V) :=
  ∃ u, Tasks.Fire m t i 0 act (.running u) ∧ Matches z u

def resumeOrSpawn (cur : Raw.Cursor C) (p : Program) (op : Op) (q : Raw.Config C) :
    Action C V :=
  match op with
  | .spawn fid =>
    match Raw.beginAt cur p fid with
    | none => .fault .unknownCallee
    | some child => .spawn 0 ⟨child,none⟩ (fun _ => ⟨q,none⟩)
  | _ => .next ⟨q,none⟩

omit [DecidableEq V] in
theorem advances {v : V} (live : e.status = .running ∨ e.status = .switched) :
    enact cur p op v e = resumeOrSpawn cur p op e.state := by
  rcases live with h|h <;> cases op <;> simp only [enact,h,resumeOrSpawn] <;> rfl

theorem resumeAction (m : Model C V) (same : Matches x t) (r : Signal V)
    (still : e.status ≠ .returned) (no : s.next = x.pool.next) :
    Follows m (told t x.pool.current.id y r) x.pool.current.id
      (.next ⟨e.state,none⟩) ⟨s,stacks cur p x op s e⟩ :=
  ⟨_,.next,movedTable same r still no⟩

theorem advanceAction (m : Model C V) (same : Matches x t) (r : Signal V)
    (fresh : x.pool.current.id < x.pool.next)
    (still : e.status ≠ .returned)
    (step : Growth op x.pool.next s.next)
    (target : ∀ i, op = .spawn i → defined p i) :
    Follows m (told t x.pool.current.id y r) x.pool.current.id
      (resumeOrSpawn cur p op e.state) ⟨s,stacks cur p x op s e⟩ := by
  by_cases isSpawn : ∃ i, op = .spawn i
  · obtain ⟨id,rfl⟩ := isSpawn
    obtain ⟨child,begins⟩ := (definedAt (cur := cur)).mp (target id rfl)
    simp only [resumeOrSpawn,begins]
    rcases step with no|⟨yes,_⟩
    · exact ⟨_,.spawnNo,movedTable same r still no⟩
    · exact ⟨_,.spawnYes,forkedTable same r fresh still yes begins⟩
  have no : s.next = x.pool.next := step.resolve_right (fun h => isSpawn h.2)
  have eq : resumeOrSpawn cur p op e.state = (Tasks.Action.next ⟨e.state,none⟩ : Action C V) := by
    cases op with
    | spawn i => exact (isSpawn ⟨i,rfl⟩).elim
    | _ => rfl
  rw [eq]
  exact resumeAction m same r still no

theorem action (m : Model C V) (same : Matches x t) (r : Signal V)
    (fresh : x.pool.current.id < x.pool.next)
    (target : ∀ i, op = .spawn i → defined p i)
    (live : (commit cur p c x a op e).pool.stop = .live) :
    Follows m (told t x.pool.current.id y r) x.pool.current.id
      (enact cur p op a.value e) (commit cur p c x a op e) := by
  let base := {x.pool with spent := e.state.ticks}
  let out := transit c base a op e.status e.mark
  have advance (yes : e.status = .running ∨ e.status = .switched) :
      Follows m (told t x.pool.current.id y r) x.pool.current.id
        (enact cur p op a.value e) (commit cur p c x a op e) := by
    rw [advances yes]
    exact advanceAction m same r fresh (by grind) (growth _ _ _ _ _ _) target
  cases status : e.status with
  | running => exact advance (.inl status)
  | switched => exact advance (.inr status)
  | abort why => simp [commit,status,transit] at live
  | returned =>
    have away : x.pool.current.id ≠ Tasks.mainId := by
      intro isMain
      simp [Tasks.mainId] at isMain
      simp [commit,status,transit,finish,isMain] at live
    have no : out.next = x.pool.next := by
      simp only [out,status,transit,finishCursor]
      rfl
    simp only [enact,status]
    exact ⟨_,.finish away,finishedTable same r _ status no⟩

#print axioms advances
#print axioms resumeAction
#print axioms advanceAction
#print axioms action
end Makoto.S1.Cooperative.Network.Registry.Simulation
