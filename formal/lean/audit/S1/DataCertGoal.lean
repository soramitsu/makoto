import DataCertTerm

/-! Whole obligations as questions to the direct checker. `transfers` proves
    that an answer to the question makes the obligation valid. `exact` proves
    that nothing is lost when all hypotheses are kept. -/
namespace Makoto.S1.Raw.Full.Goal.Cert
open Schema NativeProof
open NativeProof.RawGround (Raw V)
open NativeProof.BinderRead (Source)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

/-- The declarations, the claim and the premises that the checker reads. -/
structure Question where
  decls : List MixedDeclarations.Decl
  claim : Raw
  premises : List Raw

/-- The kind of a declared binder. The checker has no value for `Unit`. -/
def declared : Ty → Option BinderRead.Kind
  | .Int _ | .MathInt => some .int
  | .Bool => some .bool
  | .Unit => some .other
  | _ => none

def declare (ids : Nat → Nat) (x : Var) : Option MixedDeclarations.Decl := (declared x.ty).map fun k => (ids x.id,k)

def formula (xs : List Var) (ids : Nat → Nat) (d : Nat) (t : Term) : Option Raw :=
  match term xs ids d t with
  | some (.proposition,r) => some r
  | _ => none

/-- The hypotheses at the positions that `keep` selects. -/
def kept (keep : Nat → Bool) (hs : List Term) : List Term := (hs.zipIdx.filter fun x => keep x.2).map (·.1)

/-- The question of an obligation. Distinct binders need distinct identities. -/
def question (ids : Nat → Nat) (keep : Nat → Bool) (d : Nat) (g : Obligation) : Option Question := do
  let ds ← g.binders.mapM (declare ids)
  guard (MixedDeclarations.initialize ds 0).isSome
  let claim ← formula g.binders ids d g.claim
  let premises ← (kept keep g.hyps).mapM (formula g.binders ids d)
  return ⟨ds,claim,premises⟩

/-- What the checker establishes for a question. -/
def Question.Holds (q : Question) (d : Nat) : Prop :=
  ∀ rho : Nat → Source Unit, MixedDeclarations.Typed q.decls rho →
    (∀ r ∈ q.premises, raws d r (MixedGoal.sourceEnv q.decls rho) = some (.p true)) →
      raws d q.claim (MixedGoal.sourceEnv q.decls rho) = some (.p true)

variable {p : Program} {g : Obligation} {q : Question} {ids : Nat → Nat} {keep : Nat → Bool} {d : Nat}
  {xs : List Var} {ρ : Valuation} {env : RawGround.Env}

theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨y,one,zs,rest,rfl⟩ := h
    obtain ⟨len,all⟩ := ih rest
    refine ⟨by simp [len],fun i a here => ?_⟩
    cases i with
    | zero => cases here; exact ⟨y,rfl,one⟩
    | succ i => exact all i a here

theorem mappedAll {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  obtain ⟨len,all⟩ := mapped h
  constructor
  · intro x inside
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨y,there,eq⟩ := all i x here
    exact ⟨y,List.mem_iff_getElem?.mpr ⟨i,there⟩,eq⟩
  · intro y inside
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp inside
    have low : i < xs.length := by
      have := (List.getElem?_eq_some_iff.mp here).1; omega
    obtain ⟨z,there,eq⟩ := all i xs[i] (List.getElem?_eq_getElem low)
    rw [here] at there; cases there
    exact ⟨_,List.getElem_mem low,eq⟩

theorem keptIn {hs : List Term} {t : Term} (h : t ∈ kept keep hs) : t ∈ hs := by
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp h
  exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp inside).1

theorem keptAll {hs : List Term} : kept (fun _ => true) hs = hs := by
  rw [kept,List.filter_eq_self.mpr (fun _ _ => rfl),List.zipIdx_map_fst]

theorem unpack (made : question ids keep d g = some q) :
    g.binders.mapM (declare ids) = some q.decls ∧ (∃ table, MixedDeclarations.initialize q.decls 0 = some table) ∧
      formula g.binders ids d g.claim = some q.claim ∧
      (kept keep g.hyps).mapM (formula g.binders ids d) = some q.premises := by
  simp only [question,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at made
  obtain ⟨ds,one,_,fine,claim,two,ps,three,rfl⟩ := made
  refine ⟨one,Option.isSome_iff_exists.mp ?_,two,three⟩
  by_cases h : (MixedDeclarations.initialize ds 0).isSome = true
  · exact h
  · simp [guard,h] at fine

/-! Formulas. -/

/-- The variables of a question have distinct identities. This follows from the
    check in `question` and is no premise of the theorems below. A raw term of
    this fragment binds no variable, so no other identity can repeat. -/
theorem distinct (made : question ids keep d g = some q) : (g.binders.map fun x => ids x.id).Nodup := by
  obtain ⟨binders,⟨table,built⟩,_⟩ := unpack made
  have same : g.binders.map (fun x => ids x.id) = q.decls.map (·.1) := by
    refine List.ext_getElem? fun i => ?_
    obtain ⟨len,all⟩ := mapped binders
    rw [List.getElem?_map,List.getElem?_map]
    cases here : g.binders[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp here
      rw [List.getElem?_eq_none_iff.mpr (by omega)]; rfl
    | some x =>
      obtain ⟨e,there,made⟩ := all i x here
      rw [there]
      obtain ⟨k,_,rfl⟩ := Option.map_eq_some_iff.mp made
      rfl
  rw [same]
  exact ((MixedDeclarations.accepted q.decls 0).mp (by rw [built]; rfl)).2.2

theorem formulaAgrees {t : Term} {r : Raw} (reads : Reads xs ids ρ env) (made : formula xs ids d t = some r) :
    raws d r env = some (.p true) ↔ t.holds p ρ := by
  unfold formula at made
  split at made <;> cases made
  rename_i found
  obtain ⟨v,value,means⟩ := agrees (p := p) reads found
  obtain ⟨b,same,rfl⟩ := means.formulaIs
  simp only at value
  rw [value]
  simpa using same

/-! From a valuation to an assignment. -/

/-- The checker's form of a logical value. -/
def sourceOf : Image → Source Unit
  | .node (.int n) _ => .num n
  | .node (.bool b) _ => .boolean b
  | _ => .num 0

/-- The assignment gives every declaration the value of its binder. -/
def assigned (xs : List Var) (ρ : Valuation) (i : Nat) : Source Unit :=
  match xs[i]? with
  | some x => sourceOf (ρ x.name)
  | none => .num 0

theorem declaredAs {x : Var} {e : MixedDeclarations.Decl} (h : declare ids x = some e) :
    declared x.ty = some e.2 ∧ e.1 = ids x.id := by
  obtain ⟨k,kind,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨kind,rfl⟩

theorem typedFrom {ds : List MixedDeclarations.Decl} (made : xs.mapM (declare ids) = some ds)
    (fit : ∀ x ∈ xs, Fit p false x.ty (ρ x.name)) : MixedDeclarations.Typed ds (assigned xs ρ) := by
  intro i id t here known
  obtain ⟨len,all⟩ := mapped made
  have low : i < xs.length := by have := (List.getElem?_eq_some_iff.mp here).1; omega
  have at' := List.getElem?_eq_getElem low
  obtain ⟨e,there,eq⟩ := all i xs[i] at'
  rw [here] at there; cases there
  obtain ⟨kind,_⟩ := declaredAs eq
  have shape := fit xs[i] (List.getElem_mem low)
  simp only [assigned,at']
  generalize ρ xs[i].name = image at shape ⊢
  revert kind shape
  cases xs[i].ty <;> intro kind shape <;> simp only [declared] at kind <;> cases kind
  all_goals first
    | exact (known rfl).elim
    | (cases shape; rfl)

/-- What an identity denotes for the checker. -/
theorem looked {ds : List MixedDeclarations.Decl} {table : MixedDeclarations.Table}
    (built : MixedDeclarations.initialize ds 0 = some table) (rho : Nat → Source Unit) {i id : Nat} {k : BinderRead.Kind}
    (here : ds[i]? = some (id,k)) : MixedGoal.sourceEnv ds rho id = match rho i with
      | .num n => some (.z n) | .boolean b => some (.b b) | .proposition b => some (.p b) | .seq _ _ => none := by
  rw [MixedGoal.sourceEnv_initialized ds 0 table built]
  simp only [MixedScalarRaw.environment,(MixedDeclarations.position built).mpr here,bind,Option.bind_some]
  cases rho i <;> rfl

theorem readsFrom {ds : List MixedDeclarations.Decl} {table : MixedDeclarations.Table}
    (made : xs.mapM (declare ids) = some ds) (built : MixedDeclarations.initialize ds 0 = some table)
    (fit : ∀ x ∈ xs, Fit p false x.ty (ρ x.name)) :
    Reads xs ids ρ (MixedGoal.sourceEnv ds (assigned xs ρ)) := by
  intro x inside k kind
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨e,there,eq⟩ := (mapped made).2 i x at'
  obtain ⟨_,id⟩ := declaredAs eq
  have shape := fit x inside
  rw [← id,looked built _ (k := e.2) there]
  simp only [assigned,at']
  generalize ρ x.name = image at shape ⊢
  revert kind shape
  cases x.ty <;> intro kind shape <;> simp only [carrierOf] at kind <;> cases kind <;> cases shape
  · exact ⟨_,rfl,fun _ => .boolean⟩
  · exact ⟨_,rfl,fun _ => .integer⟩
  · exact ⟨_,rfl,fun _ => .integer⟩

/-- For every valuation that fits the binders there is an assignment on which the
    question has the meaning of the obligation: the claim, and each hypothesis
    in its place. -/
theorem faithful (made : question ids keep d g = some q) (fit : ∀ x ∈ g.binders, Fit p false x.ty (ρ x.name)) :
    ∃ rho : Nat → Source Unit, MixedDeclarations.Typed q.decls rho ∧
      (raws d q.claim (MixedGoal.sourceEnv q.decls rho) = some (.p true) ↔ g.claim.holds p ρ) ∧
      ∀ (i : Nat) h, (kept keep g.hyps)[i]? = some h → ∃ r, q.premises[i]? = some r ∧
        (raws d r (MixedGoal.sourceEnv q.decls rho) = some (.p true) ↔ h.holds p ρ) := by
  obtain ⟨binders,⟨table,built⟩,claim,premises⟩ := unpack made
  have reads := readsFrom binders built fit
  refine ⟨_,typedFrom binders fit,formulaAgrees reads claim,fun i h at' => ?_⟩
  obtain ⟨r,there,eq⟩ := (mapped premises).2 i h at'
  exact ⟨r,there,formulaAgrees reads eq⟩

/-- A question that holds makes its obligation valid. The question may leave
    out hypotheses. -/
theorem transfers (made : question ids keep d g = some q) (holds : q.Holds d) : g.Valid p := by
  intro ρ fit hyps
  obtain ⟨binders,⟨table,built⟩,claim,premises⟩ := unpack made
  have reads := readsFrom binders built fit
  refine (formulaAgrees reads claim).mp (holds _ (typedFrom binders fit) fun r inside => ?_)
  obtain ⟨t,member,eq⟩ := (mappedAll premises).2 r inside
  exact (formulaAgrees reads eq).mpr (hyps t (keptIn member))

/-! From an assignment to a valuation. -/

def imageOf (ty : Ty) : Source Unit → Image
  | .num n => if ty = .Unit then .unit else .int n
  | .boolean b => if ty = .Unit then .unit else .bool b
  | _ => .unit

def valued (xs : List Var) (rho : Nat → Source Unit) : Valuation := fun name =>
  match xs.findIdx? (fun x => x.name = name) with
  | some i => match xs[i]? with | some x => imageOf x.ty (rho i) | none => .unit
  | none => .unit

/-- Different positions have different names, because their identities differ. -/
theorem valuedAt {ds : List MixedDeclarations.Decl} {table : MixedDeclarations.Table}
    (made : xs.mapM (declare ids) = some ds) (built : MixedDeclarations.initialize ds 0 = some table)
    (rho : Nat → Source Unit) {i : Nat} {x : Var} (at' : xs[i]? = some x) :
    valued xs rho x.name = imageOf x.ty (rho i) := by
  obtain ⟨len,all⟩ := mapped made
  have found : xs.findIdx? (fun y => y.name = x.name) = some i := by
    obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp at'
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨low,by simp [eq],fun j less => ?_⟩
    simp only [decide_eq_true_eq]
    intro same
    injection same with same _
    obtain ⟨e,one,first⟩ := all j xs[j] (List.getElem?_eq_getElem (by omega))
    obtain ⟨f,two,second⟩ := all i x at'
    have a := (declaredAs first).2
    have b := (declaredAs second).2
    have one := (MixedDeclarations.position built (id := e.1) (t := e.2)).mpr one
    have two := (MixedDeclarations.position built (id := f.1) (t := f.2)).mpr two
    rw [a,same,← b,two] at one
    injection one with one
    have := congrArg Prod.fst one
    simp only at this
    omega
  simp only [valued,found,at']

theorem backward {ds : List MixedDeclarations.Decl} {table : MixedDeclarations.Table}
    (made : xs.mapM (declare ids) = some ds) (built : MixedDeclarations.initialize ds 0 = some table)
    {rho : Nat → Source Unit} (typed : MixedDeclarations.Typed ds rho) :
    (∀ x ∈ xs, Fit p false x.ty (valued xs rho x.name)) ∧ Reads xs ids (valued xs rho) (MixedGoal.sourceEnv ds rho) := by
  constructor
  · intro x inside
    obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨⟨id,k⟩,there,eq⟩ := (mapped made).2 i x at'
    obtain ⟨kind,_⟩ := declaredAs eq
    have type := typed i id k there
    rw [valuedAt made built rho at']
    generalize rho i = v at type ⊢
    revert kind type
    cases x.ty <;> intro kind type <;> simp only [declared] at kind <;> cases kind
    · cases v <;> exact .unit
    all_goals
      have type := type (by simp)
      cases v <;> cases type
      first | exact .bool | exact .int (by simp) | exact .math
  · intro x inside k kind
    obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨⟨id,j⟩,there,eq⟩ := (mapped made).2 i x at'
    obtain ⟨known,same⟩ := declaredAs eq
    have type := typed i id j there
    simp only at same known
    rw [valuedAt made built rho at',← same,looked built rho there]
    generalize rho i = v at type ⊢
    revert kind known type
    cases x.ty <;> intro kind known type <;> simp only [carrierOf,declared] at kind known <;> cases kind <;> cases known
    all_goals
      have type := type (by simp)
      cases v <;> cases type
      first
        | exact ⟨_,rfl,fun _ => by simp only [imageOf]; exact .boolean⟩
        | exact ⟨_,rfl,fun _ => by simp only [imageOf]; exact .integer⟩

/-- With all hypotheses the question and the obligation are equivalent. -/
theorem exact (made : question ids (fun _ => true) d g = some q) : g.Valid p ↔ q.Holds d := by
  refine ⟨fun valid rho typed hyps => ?_,transfers made⟩
  obtain ⟨binders,⟨table,built⟩,claim,premises⟩ := unpack made
  obtain ⟨fit,reads⟩ := backward (p := p) binders built typed
  refine (formulaAgrees reads claim).mpr (valid _ fit fun t inside => ?_)
  rw [keptAll] at premises
  obtain ⟨r,member,eq⟩ := (mappedAll premises).1 t inside
  exact (formulaAgrees reads eq).mp (hyps r member)

#print axioms distinct
#print axioms faithful
#print axioms transfers
#print axioms exact
end Makoto.S1.Raw.Full.Goal.Cert
