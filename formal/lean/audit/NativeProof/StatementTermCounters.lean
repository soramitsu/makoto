import audit.NativeProof.StatementTermGoal

/-! The printer counters never decrease.

`StatementTermSource` models the three `u64` counters `next_z`, `next_witness` and
`next_let` as natural numbers. The models agree on a run exactly when no increment starts
at `u64::MAX`. The generated model changes a counter only in `choose`, by adding one to
`nextWitness` or `nextLet` and by setting `nextZ` to the result of `search`, which adds one
per iteration. This module proves that no operation of the model decreases a counter on
success (`Mono`): every primitive, the generated `term` with its loops, `isolate`, and the
generated statement frame as the replay driver runs it (`goal_mono`). So on a successful run
every intermediate counter value is at most the final one, and when the final values are below
`2 ^ 32`, as the replay driver checks for each statement, no increment of that run starts at
`u64::MAX`. -/

namespace NativeProof.StatementTermCounters
open StatementTermSource
open StatementTerms (capture propagate)

/-- The counters of `q` are at least those of `p`. -/
def Le (p q : Printer) : Prop :=
  p.nextZ ≤ q.nextZ ∧ p.nextWitness ≤ q.nextWitness ∧ p.nextLet ≤ q.nextLet

theorem Le.refl (p : Printer) : Le p p := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Le.trans {p q r : Printer} (a : Le p q) (b : Le q r) : Le p r :=
  ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2.1 b.2.1, Nat.le_trans a.2.2 b.2.2⟩

/-- A successful run of `x` never decreases a counter. A structure, so that `intro` in the
tactic below does not unfold it. -/
structure Mono {α} (x : PM α) : Prop where
  run : ∀ p a q, x p = Except.ok (a, q) → Le p q

theorem mono_pure {α} (a : α) : Mono (pure a : PM α) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  cases h
  exact Le.refl _

theorem mono_throw {α} (e : String) : Mono (throw e : PM α) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  cases h

theorem mono_bind {α β} {x : PM α} {f : α → PM β} (hx : Mono x) (hf : ∀ a, Mono (f a)) :
    Mono (x >>= f) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  change Except.bind (x p) (fun r => f r.1 r.2) = Except.ok (b, q) at h
  cases hr : x p with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨a, s⟩ := r
    rw [hr] at h
    exact Le.trans (hx.run p a s hr) ((hf a).run s b q h)

theorem mono_seqRight {α β} {x : PM α} {y : PM β} (hx : Mono x) (hy : Mono y) : Mono (x *> y) :=
  mono_bind hx fun _ => hy

theorem mono_ite {α} {c : Prop} [Decidable c] {x y : PM α} (hx : Mono x) (hy : Mono y) :
    Mono (if c then x else y) := by
  split
  · exact hx
  · exact hy

/-- `x` never decreases a counter when run from `p`. -/
def MonoAt {α} (p : Printer) (x : PM α) : Prop := ∀ a q, x p = Except.ok (a, q) → Le p q

/-- A computation that reads the state need only be monotone from the state it read. -/
theorem mono_get_bind {α} {f : Printer → PM α} (h : ∀ p, MonoAt p (f p)) : Mono (get >>= f) :=
  ⟨fun p a q e => h p a q e⟩

theorem mono_get : Mono (get : PM Printer) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  cases h
  exact Le.refl _

theorem mono_modify (f : Printer → Printer) (hf : ∀ p, Le p (f p)) : Mono (modify f : PM Unit) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  cases h
  exact hf p

theorem mono_push (s : String) : Mono (push s) := mono_modify _ fun _ => Le.refl _
theorem mono_scopePush (id : Nat) (n : String) : Mono (scopePush id n) := mono_modify _ fun _ => Le.refl _
theorem mono_close (n : Nat) : Mono (close n) := mono_modify _ fun _ => Le.refl _
theorem mono_carrier (c : StatementCarrierSource.Ty) : Mono (carrier c) := mono_push _
theorem mono_carrierAtomic (c : StatementCarrierSource.Ty) : Mono (carrierAtomic c) := mono_push _

theorem mono_capture (x : PM Unit) (hx : Mono x) : Mono (capture x) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  change (match x p with
    | Except.ok (u, q) => Except.ok (Except.ok u, q)
    | Except.error e => Except.ok (Except.error e, p) : Except String (Except String Unit × Printer)) = _ at h
  cases hr : x p with
  | error e => rw [hr] at h; cases h; exact Le.refl _
  | ok r =>
    obtain ⟨u, s⟩ := r
    rw [hr] at h
    cases h
    exact hx.run p u _ hr

theorem mono_propagate (r : Except String Unit) : Mono (propagate r) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  cases r with
  | error e => cases h
  | ok u => cases h; exact Le.refl _

theorem mono_lookup (id : Nat) : Mono (lookup id) := by
  unfold lookup
  refine mono_get_bind fun p => ?_
  split
  · intro a q h
    cases h
    exact Le.refl _
  · intro a q h
    cases h

/-- `search` returns a `next_z` value at least the one it starts from. -/
theorem search_mono (sc : List (Nat × String)) :
    ∀ (k : Nat) (w : String) (z : Nat) (n : String) (z' : Nat), search sc k w z = some (n, z') → z ≤ z'
  | 0, _, _, _, _, h => by cases h
  | k + 1, w, z, n, z', h => by
    simp only [search] at h
    split at h
    · exact Nat.le_trans (Nat.le_succ z) (search_mono sc k _ (z + 1) n z' h)
    · cases h; exact Nat.le_refl _

/-- The tail of `choose` sets `nextZ` from the state it reads, so it is monotone only from that
state; `mono_get_bind` takes care of this, as nothing runs between the read and the set. -/
theorem mono_choose (b : Bv) : Mono (choose b) := by
  obtain ⟨id, sp⟩ := b
  unfold choose
  simp only []
  cases sp with
  | Fixed s =>
    refine mono_bind (mono_pure _) fun y => mono_get_bind fun p => ?_
    split
    · rename_i n z found
      intro a q h
      cases h
      exact ⟨search_mono _ _ _ _ _ _ found, Nat.le_refl _, Nat.le_refl _⟩
    · intro a q h
      cases h
  | Witness =>
    refine mono_bind mono_get fun r => mono_bind (mono_modify _ fun q => ?_) fun _ =>
      mono_bind (mono_pure _) fun y => mono_get_bind fun p => ?_
    · exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _⟩
    · split
      · rename_i n z found
        intro a q h
        cases h
        exact ⟨search_mono _ _ _ _ _ _ found, Nat.le_refl _, Nat.le_refl _⟩
      · intro a q h
        cases h
  | MatchLet =>
    refine mono_bind mono_get fun r => mono_bind (mono_modify _ fun q => ?_) fun _ =>
      mono_bind (mono_pure _) fun y => mono_get_bind fun p => ?_
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ _⟩
    · split
      · rename_i n z found
        intro a q h
        cases h
        exact ⟨search_mono _ _ _ _ _ _ found, Nat.le_refl _, Nat.le_refl _⟩
      · intro a q h
        cases h

theorem mono_openB (b : Bv) : Mono (openB b) :=
  mono_bind (mono_choose b) fun _ => mono_bind (mono_scopePush _ _) fun _ => mono_pure _

/-- Close a goal `Mono x` for a composite of the primitives. Recursive calls are left. -/
syntax "mono_step" : tactic
macro_rules
  | `(tactic| mono_step) => `(tactic| first
    | intro _
    | exact mono_pure _
    | exact mono_push _
    | exact mono_scopePush _ _
    | exact mono_close _
    | exact mono_propagate _
    | exact mono_carrier _
    | exact mono_carrierAtomic _
    | exact mono_lookup _
    | exact mono_choose _
    | exact mono_openB _
    | apply mono_bind
    | apply mono_seqRight
    | apply mono_ite
    | apply mono_capture
    | split)

mutual
theorem mono_term : (t : Term) → Mono (term t)
  | .Var _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Const _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Hole => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Ctor .. => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .SpecFn .. => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Int _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Nat _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .True => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .False => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .BTrue => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .BFalse => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Unit => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Type _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .App h args => by
    simp only [term]
    repeat' mono_step
    all_goals first | exact mono_term _ | exact mono_forApp _
  | .Infix _ a b => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Not a => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Neg a => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .BNot a => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Forall _ _ body => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Exists _ _ body => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Let _ _ v body => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Ite c a b => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Dite _ c a b => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .CIte _ c a b => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .CDite _ _ c a b => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .Match sc arms => by
    simp only [term]
    repeat' mono_step
    all_goals first | exact mono_term _ | exact mono_forMatch _
  | .Proj e _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .StructLit _ fields => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_forStructLit _ _
  | .StructUpdate e _ v => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
  | .ListLit _ xs => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_forListLit _ _
  | .NoneLit _ => by
    simp only [term]
    repeat' mono_step
    all_goals exact mono_term _
termination_by structural t => t
theorem mono_forApp : (xs : List Term) → Mono (forApp xs)
  | [] => by simp only [forApp]; exact mono_pure _
  | _ :: _ => by
    simp only [forApp]
    repeat' mono_step
    all_goals first | exact mono_term _ | exact mono_forApp _
termination_by structural xs => xs
theorem mono_forMatch : (xs : List (Pat × Term)) → Mono (forMatch xs)
  | [] => by simp only [forMatch]; exact mono_pure _
  | (_, _) :: _ => by
    simp only [forMatch]
    repeat' mono_step
    all_goals first | exact mono_term _ | exact mono_forMatch _
termination_by structural xs => xs
theorem mono_forStructLit : (k : Nat) → (xs : List (String × Term)) → Mono (forStructLit k xs)
  | _, [] => by simp only [forStructLit]; exact mono_pure _
  | _, (_, _) :: _ => by
    simp only [forStructLit]
    repeat' mono_step
    all_goals first | exact mono_term _ | exact mono_forStructLit _ _
termination_by structural _ xs => xs
theorem mono_forListLit : (k : Nat) → (xs : List Term) → Mono (forListLit k xs)
  | _, [] => by simp only [forListLit]; exact mono_pure _
  | _, _ :: _ => by
    simp only [forListLit]
    repeat' mono_step
    all_goals first | exact mono_term _ | exact mono_forListLit _ _
termination_by structural _ xs => xs
end

theorem mono_isolate (x : PM Unit) (hx : Mono x) : Mono (StatementTerms.isolate x) := by
  refine ⟨fun p => ?_⟩
  intro b q h
  simp only [StatementTerms.isolate] at h
  cases hr : x { p with out := "" } with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨u, s⟩ := r
    have le := hx.run _ u s hr
    rw [hr] at h
    cases h
    exact le

theorem mono_foldlM {σ α} (f : σ → α → PM σ) (hf : ∀ s a, Mono (f s a)) :
    ∀ (xs : List α) (init : σ), Mono (xs.foldlM f init)
  | [], init => mono_pure init
  | a :: rest, init => by
    simp only [List.foldlM]
    exact mono_bind (hf init a) fun s => mono_foldlM f hf rest s

theorem mono_premises (printTerm : Term → PM String) (hp : ∀ t, Mono (printTerm t)) (indent : String) :
    ∀ (hyps : List Term) (k : Nat) (out : String),
      Mono (StatementFrameSource.premises printTerm indent hyps k out)
  | [], _, out => mono_pure out
  | h :: rest, k, out => by
    simp only [StatementFrameSource.premises]
    exact mono_bind (hp h) fun _ => mono_premises printTerm hp indent rest (k + 1) _

/-- The complete statement run of the replay driver never decreases a counter. -/
theorem goal_mono (ds : List (Bv × StatementCarrierSource.Ty)) (ps : List Term) (c : Term) :
    Mono (StatementFrameSource.run openB (fun k => StatementTerms.isolate (carrier k))
      (fun t => StatementTerms.isolate (term t)) ds ps c) := by
  have hc : ∀ k, Mono (StatementTerms.isolate (carrier k)) := fun k => mono_isolate _ (mono_carrier k)
  have ht : ∀ t, Mono (StatementTerms.isolate (term t)) := fun t => mono_isolate _ (mono_term t)
  have hb : ∀ s d, Mono (StatementFrameSource.binder openB (fun k => StatementTerms.isolate (carrier k)) s d) := by
    intro ⟨out, names⟩ ⟨b, k⟩
    simp only [StatementFrameSource.binder]
    repeat' (first | mono_step | exact hc _)
  simp only [StatementFrameSource.run]
  repeat'
    first
      | mono_step
      | exact hc _
      | exact ht _
      | exact mono_foldlM _ hb _ _
      | exact mono_premises _ ht _ _ _ _

end NativeProof.StatementTermCounters
