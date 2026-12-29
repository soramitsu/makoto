import SharedHeapSchedule

/-! Per-action ownership conditions. A successful check at every live
    frame gives an ownership trace for every scheduler execution, without
    supplying a sequence of heap updates as an additional input. The view
    counts frame and completed-result owners. Cell payloads and external
    answers must have no independent owners outside this projection. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {Q V F : Type} [DecidableEq V] {view : View Q V}
    {m : Tasks.Machine Q V F} {spec : Tasks.Spec Q V} {root tag i : Nat}
    {a b : Tasks.Pool Q V} {s : State} {q : Q}

/-- Only the selected frame, the affected worker (if any) and the old
    table of owners enter the local count equation. A lock result must
    be covered for every successful invocation of its callback. -/
def localGoals (v : View Q V) (machine : Tasks.Machine Q V F) (a : Tasks.Pool Q V)
    (s : State) (i : Nat) (q : Q) : Tasks.Action Q V F → Prop
  | .next q' => ∃ t, Balance s t (v.stack q) (v.stack q')
  | .host reply k => ∀ x, reply x → ∃ t, Balance s t (v.stack q) (v.stack (k x))
  | .fault _ => True
  | .ret x => i ≠ Tasks.mainId → ∃ t, Balance s t (v.stack q) (v.result x)
  | .spawn _ child k =>
    (∃ t, Balance s t (v.stack q) (v.stack (k none))) ∧
    ∃ t, Balance s t (v.stack q) (v.stack (k (some a.tasks.next)) ++ v.stack child)
  | .join j tag k => ∀ x, a.tasks.read j = some (.done tag x) →
    ∃ t, Balance s t (v.stack q ++ v.result x) (v.stack (k x))
  | .newCell _ k => ∃ t, Balance s t (v.stack q) (v.stack (k a.cells.next))
  | .intoInner j kind tag k => ∀ x, a.cells.read j = some ⟨kind,tag,x⟩ →
    ∃ t, Balance s t (v.stack q) (v.stack (k x))
  | .withLock j tag call => ∀ old o after result, a.cells.read j = some ⟨.mutex,tag,old⟩ →
    call.body old o (.ok (after,result)) →
    ∃ t, Balance s t (v.stack q) (v.stack (call.resume result))
  | .atomic j tag op => ∀ x, a.cells.read j = some ⟨.atomic,tag,x⟩ →
    ∃ t, Balance s t (v.stack q) (v.stack (op.commit (machine.wrap tag) x).1)

def discipline (view : View Q V) (m : Tasks.Machine Q V F) (spec : Tasks.Spec Q V)
    (root : Nat) : Prop :=
  ∀ (a : Tasks.Pool Q V) s i tag q, a.Valid spec root → Aligned view s a.tasks →
    a.tasks.read i = some (.live tag q) → localGoals view m a s i q (m.dispatch q)

theorem liftFire {action : Tasks.Action Q V F}
    (valid : a.Valid spec root) (active : a.tasks.read i = some (.live tag q))
    (ok : localGoals view m a s i q action)
    (fire : Tasks.Fire m a i tag action (.running b)) :
    ∃ t, Update view s a.tasks t b.tasks := by
  have idx := (valid.tasks.2 _ _ active).1.2
  cases fire with
  | next =>
    obtain ⟨t,h⟩ := ok
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | host answer =>
    obtain ⟨t,h⟩ := ok _ answer
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | finish other =>
    obtain ⟨t,h⟩ := ok other
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | spawnNo =>
    obtain ⟨t,h⟩ := ok.1
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | spawnYes =>
    obtain ⟨t,h⟩ := ok.2
    exact ⟨t,.fork idx (by rw [active]; exact h)⟩
  | @join j _ _ _ done =>
    have worker := (valid.tasks.2 _ _ done).1.2
    have other : j ≠ i := by
      intro same
      rw [same,active] at done
      cases done
    obtain ⟨t,h⟩ := ok _ done
    exact ⟨t,.reap idx worker other (by rw [active,done]; exact h)⟩
  | newCell =>
    obtain ⟨t,h⟩ := ok
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | intoInner found =>
    obtain ⟨t,h⟩ := ok _ found
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | withLock found ran =>
    obtain ⟨t,h⟩ := ok _ _ _ _ found ran
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩
  | atomic found =>
    obtain ⟨t,h⟩ := ok _ found
    exact ⟨t,.edit idx (by rw [active]; exact h)⟩

theorem liftStep (policy : discipline view m spec root) (valid : a.Valid spec root)
    (aligned : Aligned view s a.tasks) (move : Tasks.Step m (.running a) (.running b)) :
    ∃ t, Coupled m view a s b t := by
  have keep := move
  cases move with
  | schedule active fired =>
    obtain ⟨t,h⟩ := liftFire valid active (policy _ _ _ _ _ valid aligned active) fired
    exact ⟨t,keep,h⟩

end Makoto.S1.Raw.Full.SharedHeap.Schedule
