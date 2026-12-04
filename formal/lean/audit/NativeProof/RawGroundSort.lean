import audit.NativeProof.RawGroundScope

namespace NativeProof.RawGround

private theorem args_typed (go : Raw → Option Kind) (xs : List Raw) (ks : List Kind)
    (ok : xs.mapM go=some ks) : ∀ x ∈ xs, ∃ k, go x=some k := by
  induction xs generalizing ks with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨k,h,rest,hr,_⟩ := ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨k,h⟩
    · exact ih _ hr y hm

theorem inferred_scopes (f : Nat) (t : Raw) (Γ : Context) (k : Kind)
    (ok : infer f t Γ=some k) : scopeSafe f t Γ := by
  induction f generalizing t Γ k with
  | zero => simp [infer] at ok
  | succ f ih =>
    cases t with
    | var i =>
      cases h : Γ i <;> simp [infer,h] at ok
      exact ⟨_,h⟩
    | int | nat | prop | bool | unit => trivial
    | unsupported | const => simp [infer] at ok
    | unary op x =>
      simp only [infer,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,h,_⟩ := ok; exact ih _ _ _ h
    | infixOp op x y =>
      simp only [infer,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,hx,_,hy,_⟩ := ok; exact ⟨ih _ _ _ hx, ih _ _ _ hy⟩
    | app fn xs =>
      cases fn <;> simp only [infer,bind,Option.bind_eq_some_iff] at ok <;> try contradiction
      obtain ⟨ks,h,_⟩ := ok
      intro x hx; obtain ⟨k,hk⟩ := args_typed _ _ _ h x hx
      exact ih x Γ k hk
    | list elem xs =>
      cases elem <;> simp only [infer,bind,Option.bind_eq_some_iff] at ok <;> try contradiction
      obtain ⟨ks,h,_⟩ := ok
      intro x hx; obtain ⟨k,hk⟩ := args_typed _ _ _ h x hx
      exact ih x Γ k hk
    | letE i kind rhs body =>
      simp only [infer,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,hr,_,guarded,hb⟩ := ok
      have free : Γ i=.free := by
        apply Classical.byContradiction; intro bad
        simp [guard,bad] at guarded
      exact ⟨free,ih _ _ _ hr,ih _ _ _ hb⟩
    | ite form cond lhs rhs =>
      simp only [infer,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,hc,_,_,_,guarded,_,hx,_,hy,_⟩ := ok
      have free : ∀ i, form.witness=some i → Γ i=.free := by
        intro i hi; apply Classical.byContradiction; intro bad; simp [guard,hi,bad] at guarded
      exact ⟨free,ih _ _ _ hc,ih _ _ _ hx,ih _ _ _ hy⟩

theorem sorted_raw (cap f : Nat) (t : Raw) (Γ : Context) (ρ : Env) (k : Kind) (v : V)
    (typed : Typed Γ ρ) (sorted : infer f t Γ=some k)
    (ok : machine (evaluator (hostInstruction cap)) f t ρ=some v) :
    walk lexical (evaluator sourceInstruction) f t ρ=some v :=
  scoped_acceptance _ _ _ _ _ _ typed (inferred_scopes _ _ _ _ sorted) ok

theorem closed_proposition (cap f : Nat) (t : Raw) (b : Bool)
    (sorted : infer f t (fun _ => .free)=some .proposition) (ok : computedClaim cap f t=some b) :
    walk lexical (evaluator sourceInstruction) f t (fun _ => none)=some (.p b) :=
  computed_claim _ _ _ _ (inferred_scopes _ _ _ _ sorted) ok

end NativeProof.RawGround
