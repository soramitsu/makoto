import GateDrive

/-! A successful driver cannot silently skip a step to fit a smaller
    budget. If two budgets both permit a running transition, their
    continuation states agree. -/
namespace Makoto.S1.GateRaw.Drive
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {f : Func} {obs : Obs} {b b' : Raw.Budget}
  {c d : Cursor} {a : Raw.Advice} {s t : Machine.Memory obs} {n : Nat}

private theorem actSame {op : Raw.Op}
    (h : (Raw.act Raw.source b c op).status = .running)
    (k : (Raw.act Raw.source b' c op).status = .running) :
    Raw.act Raw.source b c op = Raw.act Raw.source b' c op := by
  cases op <;> try rfl
  simp only [Raw.act] at h k ⊢
  split at h <;> try contradiction
  split at k <;> try contradiction
  rename_i room room'
  rw [if_neg room,if_neg room']

private theorem fetchSame {code : Option (Stmt × Raw.Block)} {tail : Stack}
    (h : (Raw.fetch Raw.source p b a c tail code).status = .running)
    (k : (Raw.fetch Raw.source p b' a c tail code).status = .running) :
    Raw.fetch Raw.source p b a c tail code = Raw.fetch Raw.source p b' a c tail code := by
  cases code with
  | none => rfl
  | some pair =>
    obtain ⟨stmt,rest⟩ := pair
    simp only [Raw.fetch] at h k ⊢
    split at h <;> try contradiction
    rename_i go
    simp only [if_neg go] at k ⊢
    split at h <;> try contradiction
    rename_i room
    split at k <;> try contradiction
    rename_i room'
    rw [if_neg room,if_neg room']
    exact actSame h k

theorem stepSame (h : (Raw.step Raw.source p b a c).status = .running)
    (k : (Raw.step Raw.source p b' a c).status = .running) :
    Raw.step Raw.source p b a c = Raw.step Raw.source p b' a c := by
  unfold Raw.step at h k ⊢
  cases top : c.live.stack with
  | nil => rfl
  | cons head tail =>
    rw [top] at h k
    cases head with
    | block code => exact fetchSame h k
    | loop loop phase first =>
      cases phase <;> try rfl
      simp only [Raw.dispatch,Raw.phaseStep] at h k ⊢
      split at h <;> try contradiction
      split at k <;> try contradiction
      rename_i room room'
      rw [if_neg room,if_neg room']

abbrev Completes (p : Schema.Program) (f : Func) (b : Raw.Budget) (n : Nat) (c : Cursor)
    (m : Machine.Memory obs) :=
  Machine.Returns (fun _ _ _ _ => True) (drive Raw.source (Machine.engine obs) p f b n c m)

theorem shorter (act : effectAt Raw.source (Machine.engine obs) p f s c.live.stack =
      .ok ⟨t,a,none⟩)
    (ctrl : Advances p a c d none) (ok : Completes p f b n c s) :
    ∃ fuel, n = fuel+1 ∧ Completes p f b fuel d t := by
  cases n with
  | zero => exact False.elim ok
  | succ n =>
    refine ⟨n,rfl,?_⟩
    unfold Completes at ok
    rw [drive] at ok
    split at ok <;> try contradiction
    dsimp only at ok
    rw [act] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    cases stat : (Raw.step Raw.source p b a c).status <;>
      rw [stat] at ok <;> try contradiction
    have step := ctrl (c.ticks+1) (Nat.lt_succ_self _)
    have same := stepSame stat (congrArg Prod.fst step)
    have go : (Raw.step Raw.source p b a c).state = d := by
      rw [same]; exact congrArg Prod.snd step
    rw [go] at ok
    unfold Completes
    cases run : drive Raw.source (Machine.engine obs) p f b n d t with
    | rejected => rw [run] at ok; exact False.elim ok
    | success => trivial

end Makoto.S1.GateRaw.Drive
