import WindowsPrefixWords

/-! Replay traverses the same ordered inputs as generation. A missing
    row or a failed side condition blocks the whole traversal. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {A B : Type} {emit check : A → Option B} {xs : List A} {ys : List B}
    {valid : A → Prop}

theorem traversal (h : ∀ x y, check x = some y ↔ emit x = some y ∧ valid x) :
    xs.mapM check = some ys ↔ xs.mapM emit = some ys ∧ ∀ x ∈ xs, valid x := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,List.forall_mem_cons,h,ih]
    constructor
    · rintro ⟨y,⟨head,first⟩,tail,⟨rest,all⟩,rfl⟩
      exact ⟨⟨y,head,tail,rest,rfl⟩,first,all⟩
    rintro ⟨⟨y,head,tail,rest,rfl⟩,first,all⟩
    exact ⟨y,⟨head,first⟩,tail,⟨rest,all⟩,rfl⟩

theorem existsRows :
    (∃ ys, xs.mapM emit = some ys) ↔ ∀ x ∈ xs, ∃ y, emit x = some y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨ys,built⟩
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at built
      obtain ⟨y,head,tail,rest,_⟩ := built
      exact ⟨⟨y,head⟩,tail,rest⟩
    rintro ⟨⟨y,head⟩,tail,rest⟩
    exact ⟨y::tail,by simp [head,rest]⟩

theorem indices {key : B → A} (eq : ∀ x y, emit x = some y → key y = x)
    (ok : xs.mapM emit = some ys) :
    ys.map key = xs ∧ ∀ y ∈ ys, emit (key y) = some y := by
  induction xs generalizing ys with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨y,head,tail,rest,rfl⟩ := ok
    obtain ⟨keys,each⟩ := ih rest
    rw [List.map_cons,List.forall_mem_cons,eq x y head,keys]
    exact ⟨rfl,head,each⟩

#print axioms traversal
#print axioms existsRows
#print axioms indices
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
