import TaskRegistry

/-! Local handle discipline is sufficient along *every* scheduler trace. -/

namespace Makoto.S1.Tasks.Rights

variable {Q V F : Type} [DecidableEq V] {R : RightsOf Q} {r after : Pool Q V}
  {i : TaskId} {q entry : Q} {t root : Tag} {s : Spec Q V} {m : Machine Q V F}
  {a : Action Q V F}

theorem Good.handles (g : Good R r) (active : r.tasks.read i = some (.live t q))
    (localRule : Transfer R m q a) : a.Handles r := by
  have present : ∀ x, R q x → Present r x := fun _ h => g.present _ _ ⟨_,_,active,h⟩
  cases a with
  | join => exact (present _ localRule.1).2
  | intoInner => exact present _ localRule.1
  | withLock | atomic =>
    obtain ⟨_,right⟩ := localRule.1
    exact present _ right
  | _ => trivial

theorem Good.fire (g : Good R r) (valid : r.Valid s root)
    (active : r.tasks.read i = some (.live t q)) (rule : Transfer R m q a)
    (step : Fire m r i t a (.running after)) : Good R after := by
  cases step with
  | next => exact g.resume active rule
  | host ok => exact g.resume active (rule _ ok)
  | finish => exact g.finish active _
  | spawnNo => exact g.resume active rule.1
  | spawnYes =>
    obtain ⟨add,apart⟩ := rule.2.2 r.tasks.next
      (fun tag h => g.freshTask valid tag _ _ ⟨_,_,active,h⟩ rfl)
    exact g.spawn valid active rule.2.1 add apart
  | @join _ _ _ v done =>
    obtain ⟨safe,gone⟩ := g.consume active rule.1 trivial (rule.2 v)
    exact safe.reap gone
  | newCell =>
    obtain ⟨_,add⟩ := rule r.cells.next
    exact g.allocate valid active add
  | @intoInner _ _ _ _ v found =>
    obtain ⟨safe,gone⟩ := g.consume active rule.1 rfl (rule.2 v)
    exact safe.free gone
  | @withLock _ _ _ _ _ _ result found ran =>
    exact (g.resume active (rule.2 result)).write found _
  | @atomic _ _ _ old found =>
    exact (g.resume active (rule.2 old)).write found _

def Invariant (R : RightsOf Q) : State Q V F → Prop
  | .running pool => Good R pool
  | _ => True

def Empty (R : RightsOf Q) (q : Q) := ∀ z, ¬R q z

omit [DecidableEq V] in
theorem start (empty : Empty R entry) :
    Invariant R (initial (V := V) (F := F) root entry) := by
  have no : ∀ i z, ¬Holds R (V := V)
      ⟨Table.empty.push (.live root entry),Table.empty⟩ i z := by
    rintro i z ⟨t,q,read,has⟩
    simp [Table.push,Table.put,Table.empty] at read
    obtain ⟨_,rfl,rfl⟩ := read
    exact empty _ has
  exact ⟨fun _ _ h => False.elim (no _ _ h), fun _ _ _ _ h => False.elim (no _ _ h),
    fun _ => 0, fun _ _ _ h => False.elim (no _ _ h)⟩

theorem preserve {out : State Q V F} (goals : AllGoals m s) (policy : Policy R m s)
    (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) out) :
    Invariant R out := by
  induction run with
  | refl => exact start empty
  | @step _ next prior step ih =>
    cases step with
    | schedule active fire =>
      cases next with
      | running =>
        have valid := sound goals init _ prior
        exact Good.fire ih valid active (policy _ _ (valid.tasks.2 _ _ active).2.2) fire
      | _ => trivial

theorem typed (goals : AllGoals m s) (policy : Policy R m s)
    (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) (.running r))
    (active : r.tasks.read i = some (.live t q)) : (m.dispatch q).Handles r := by
  have g : Good R r := preserve goals policy init empty run
  have valid := sound goals init _ run
  exact g.handles active (policy _ _ (valid.tasks.2 _ _ active).2.2)

theorem unowned (goals : AllGoals m s) (policy : Policy R m s)
    (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) (.running r)) (tag : Tag) :
    ¬Holds R r i (.worker mainId tag) := by
  have g : Good R r := preserve goals policy init empty run
  exact fun h => (g.present _ _ h).1 rfl

end Makoto.S1.Tasks.Rights
