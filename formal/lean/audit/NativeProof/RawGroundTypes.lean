import audit.NativeProof.RawGroundInfix

namespace NativeProof.RawGround

private def primKind : Prim → Kind
  | .number _ | .power | .word _ | .length | .get => .integer
  | .less | .eq | .not | .conjunction | .disjunction | .implies | .equiv => .proposition
  | .decide => .boolean
  | .update | .subrange | .push | .concat | .replicate | .list => .integers
  | .reject => .other

private theorem primitive_kind (op : Prim) (args : List V) (v : V)
    (ok : sourceInstruction (decode op args)=some v) : kind v=primKind op := by
  unfold decode at ok
  split at ok <;> repeat first | split at ok
  all_goals simp_all [sourceInstruction,primKind,kind] <;> subst v <;> rfl

private theorem signature_kind (op : Prim) (ks : List Kind) (k : Kind) (h : signature op ks=some k) :
    k=primKind op := by unfold signature at h; split at h <;> repeat first | split at h
                        all_goals simp_all [primKind]

private def infixKind : Infix → Kind
  | .add | .sub | .mul | .div | .mod => .integer
  | _ => .proposition

private theorem infix_signature (op : Infix) (x y k : Kind) (h : infixSort op x y=some k) :
    k=infixKind op := by
  unfold infixSort at h; split at h
  all_goals try simp [signature] at h
  all_goals repeat first | split at h
  all_goals simp_all [infixKind]

private theorem infix_kind (op : Infix) (a b v : V)
    (ok : combine (evaluator sourceInstruction) op a b=some v) : kind v=infixKind op := by
  cases op <;> simp only [combine,evaluator,Option.bind_eq_some_iff] at ok
  all_goals first
    | obtain ⟨_,_,h⟩ := ok; exact primitive_kind _ _ _ h
    | exact primitive_kind _ _ _ ok

private theorem short_kind (op : Infix) (a v : V) (ok : early op a=some v) : kind v=infixKind op := by
  cases a <;> simp [early] at ok
  rename_i b
  cases op <;> cases b <;> simp [short] at ok <;> simp [←ok,kind,infixKind]

private theorem typed_place (Γ : Context) (ρ : Env) (h : Typed Γ ρ) (i : Nat) (v : V) (k : Kind)
    (hv : kind v=k) : Typed (place Γ i (.data k)) (assign ρ i v) := by
  intro j z hz; by_cases eq : j=i
  · subst j; simp [assign] at hz; subst z; simp [place,hv]
  · simpa [place,eq] using h j z (by simpa [assign,eq] using hz)

private theorem typed_reserve (Γ : Context) (ρ : Env) (h : Typed Γ ρ) (form : Form)
    (fresh : ∀ i, form.witness=some i → Γ i=.free) : Typed (reserve form Γ) ρ := by
  unfold reserve; split
  · exact h
  · rename_i i hi; intro j z hz; have jty := h j z hz
    by_cases he : j=i
    · subst j; simp [fresh i hi] at jty
    · simpa [place,he] using jty

/-- The dynamic tagged result has the independently inferred static sort. -/
theorem source_sort (f : Nat) (t : Raw) (Γ : Context) (ρ : Env) (k : Kind) (v : V)
    (typed : Typed Γ ρ) (sorted : infer f t Γ=some k)
    (ok : machine (evaluator sourceInstruction) f t ρ=some v) : kind v=k := by
  induction f generalizing t Γ ρ k v with
  | zero => simp [infer] at sorted
  | succ f ih =>
    cases t with
    | unsupported | const => simp [infer] at sorted
    | prop | bool | unit => simp [infer] at sorted; simp [machine,walk,evaluator] at ok; simp [←ok,←sorted,kind]
    | int x | nat x =>
      simp [infer] at sorted; simp only [machine,walk,evaluator] at ok; split at ok <;> simp at ok
      simp [←ok,←sorted,kind]
    | var i =>
      cases obs : ρ i with
      | none => simp [machine,walk,fromOption,evaluator,obs] at ok
      | some z =>
        simp [machine,walk,fromOption,evaluator,obs] at ok
        subst z; simpa [infer,typed i v obs] using sorted
    | unary op x =>
      simp only [infer,bind,Option.bind_eq_some_iff] at sorted
      simp only [machine,walk,evaluator,Option.bind_eq_some_iff] at ok
      obtain ⟨xk,sx,sk⟩ := sorted; obtain ⟨xv,hx,hv⟩ := ok
      have xTag := ih x Γ ρ xk xv typed sx hx
      cases op <;> cases xv <;> cases xk <;> simp [kind] at xTag <;> simp at sk
      all_goals simp [unary,decode,sourceInstruction,GroundValues.arith] at hv
      all_goals simp [←hv,←sk,kind]
    | infixOp op x y =>
      simp only [infer,bind,Option.bind_eq_some_iff] at sorted
      obtain ⟨kx,_,ky,_,sk⟩ := sorted
      simp only [machine,walk,evaluator,Option.bind_eq_some_iff] at ok
      obtain ⟨xv,_,rest⟩ := ok
      cases branch : early op xv with
      | some z => simp [branch] at rest; subst z; exact (short_kind op xv v branch).trans (infix_signature _ _ _ _ sk).symm
      | none => simp [branch,Option.bind_eq_some_iff] at rest
                obtain ⟨yv,_,h⟩ := rest; exact (infix_kind _ _ _ _ h).trans (infix_signature _ _ _ _ sk).symm
    | list elem xs =>
      cases elem <;> simp only [infer,bind,Option.bind_eq_some_iff] at sorted <;> try contradiction
      obtain ⟨_,_,_,_,hk⟩ := sorted; simp at hk; subst k
      simp only [machine,walk,evaluator] at ok; split at ok
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok; exact primitive_kind .list _ _ h
      · contradiction
    | app fn xs =>
      cases fn <;> simp only [infer,bind,Option.bind_eq_some_iff] at sorted <;> try contradiction
      obtain ⟨ks,_,hk⟩ := sorted
      simp only [machine,walk,evaluator,Option.bind_eq_some_iff] at ok
      obtain ⟨vs,_,h⟩ := ok
      exact (primitive_kind _ _ _ h).trans (signature_kind _ _ _ hk).symm
    | letE i c rhs body =>
      simp only [infer,bind,Option.bind_eq_some_iff] at sorted
      obtain ⟨rk,sr,_,g,sb⟩ := sorted
      simp only [machine,walk,evaluator,Option.bind_eq_some_iff] at ok
      obtain ⟨rv,hr,tail⟩ := ok; split at tail
      · have rt := ih rhs Γ ρ rk rv typed sr hr
        have eq : rk=c := by
          apply Classical.byContradiction; intro ne; simp [guard,ne] at g
        exact ih body _ _ k v (typed_place Γ ρ typed i rv c (rt.trans eq)) sb tail
      · contradiction
    | ite form c x y =>
      simp only [infer,bind,Option.bind_eq_some_iff] at sorted
      obtain ⟨ck,_,_,_,_,wf,kx,sx,ky,sy,_,g,sk⟩ := sorted
      have fr : ∀ i, form.witness=some i → Γ i=.free := by
        intro i hi; apply Classical.byContradiction; intro ne; simp [guard,hi,ne] at wf
      have same : ky=kx := by apply Classical.byContradiction; intro ne; simp [guard,ne] at g
      simp at sk; subst k; subst ky; have bodyEnv := typed_reserve _ _ typed form fr
      simp only [machine,walk,evaluator,Option.bind_eq_some_iff] at ok
      obtain ⟨test,_,tail⟩ := ok
      cases h : trueOf test with
      | none => simp [h] at tail
      | some b =>
        simp only [h,Option.bind_eq_some_iff] at tail
        obtain ⟨bv,hb,hv⟩ := tail; split at hv <;> simp at hv
        subst bv; cases b
        · exact ih y _ _ _ _ bodyEnv sy hb
        · exact ih x _ _ _ _ bodyEnv sx hb

theorem sorted_result (cap f : Nat) (t : Raw) (Γ : Context) (ρ : Env) (k : Kind) (v : V)
    (typed : Typed Γ ρ) (sorted : infer f t Γ=some k)
    (ok : machine (evaluator (hostInstruction cap)) f t ρ=some v) :
    kind v=k ∧ walk lexical (evaluator sourceInstruction) f t ρ=some v :=
  ⟨source_sort _ _ _ _ _ _ typed sorted (raw_acceptance _ _ _ _ _ ok), sorted_raw _ _ _ _ _ _ _ typed sorted ok⟩

end NativeProof.RawGround
