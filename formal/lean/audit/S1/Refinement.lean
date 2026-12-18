import Soundness

/- Rules 2, chapter 04 §9.6. The input state denotes the entry parameters
   and the output state includes all final mutable referents. Clauses are
   interpreted predicates, after the separate definedness checks of §2.9. -/
namespace Makoto.S1.Refinement

variable {S V : Type}

structure Guards (S V : Type) where
  entry : S → Prop
  result : V → Prop
  finals : S → Prop
  sliceLengths : S → List Nat

def Guards.outcome (g : Guards S V) (s t : S) (v : V) : Prop :=
  g.result v ∧ g.finals t ∧ g.sliceLengths t = g.sliceLengths s

structure Contract (S V : Type) where
  inputs : List (S → Prop)
  outputs : List (S → S → V → Prop)

def Contract.pre (c : Contract S V) (g : Guards S V) (s : S) : Prop :=
  g.entry s ∧ ∀ r ∈ c.inputs, r s

def Contract.post (c : Contract S V) (g : Guards S V) (s t : S) (v : V) : Prop :=
  g.outcome s t v ∧ ∀ e ∈ c.outputs, e s t v

structure Method (S V : Type) where
  guards : Guards S V
  spec : Contract S V
  own : Option (Contract S V)

def Method.impl (m : Method S V) := m.own.getD m.spec

inductive Goal (S V : Type) where
  | input (clause : S → Prop)
  | output (clause : S → S → V → Prop)

def generate (m : Method S V) : List (Goal S V) :=
  match m.own with
  | none => []
  | some c => c.inputs.map Goal.input ++ m.spec.outputs.map Goal.output

-- No implementation requirement is a premise of its own check. Quantify
-- over arbitrary admissible outcomes, with no execution or trait guarantee
-- available to narrow the result set.
def Goal.holds (m : Method S V) : Goal S V → Prop
  | .input r => ∀ s, m.spec.pre m.guards s → r s
  | .output e => ∀ s t v, m.spec.pre m.guards s → m.impl.post m.guards s t v → e s t v

def Valid (m : Method S V) := ∀ goal ∈ generate m, goal.holds m

def Refines (g : Guards S V) (impl spec : Contract S V) : Prop :=
  ∀ s, spec.pre g s →
    impl.pre g s ∧ ∀ t v, impl.post g s t v → spec.post g s t v

theorem trans {g : Guards S V} {a b c : Contract S V}
    (ab : Refines g a b) (bc : Refines g b c) : Refines g a c := by
  intro s pre
  obtain ⟨bp,bo⟩ := bc s pre
  obtain ⟨ap,ao⟩ := ab s bp
  exact ⟨ap, fun t v post => bo t v (ao t v post)⟩

theorem valid_iff (m : Method S V) : Valid m ↔ Refines m.guards m.impl m.spec := by
  cases h : m.own with
  | none =>
    have same : m.impl = m.spec := by simp [Method.impl, h]
    rw [same]
    exact ⟨fun _ _ pre => ⟨pre,fun _ _ post => post⟩, fun _ => by simp [Valid,generate,h]⟩
  | some c =>
    have own : m.impl = c := by simp [Method.impl, h]
    constructor
    · intro ok s pre
      refine ⟨⟨pre.1,?_⟩,?_⟩
      · intro r hr
        rw [own] at hr
        exact ok (.input r) (by simp [generate, h, hr]) s pre
      · intro t v post
        exact ⟨post.1,fun e he => ok (.output e) (by simp [generate,h,he]) s t v pre post⟩
    · intro sub goal mem
      rw [generate, h] at mem
      simp only [List.mem_append, List.mem_map] at mem
      rcases mem with ⟨r,hr,rfl⟩ | ⟨e,he,rfl⟩
      · exact fun s pre => (sub s pre).1.2 r (by rwa [own])
      · exact fun s t v pre post => ((sub s pre).2 t v post).2 e he

/-- Tie the clauses to the actual function being called. Guards on entry
and return must be part of the function's verified interface. -/
def Implements (m : Method S V) (f : Function S V) : Prop :=
  (∀ s, f.pre s ↔ m.impl.pre m.guards s) ∧
  (∀ s t v, f.post s t v ↔ m.impl.post m.guards s t v)

theorem call {p : Program S V} {caller : Nat × S} {id : Nat} {m : Method S V}
    {enter : S → S} {resume : S → S → V → S} {Q : Post S V} {s : S}
    (bound : Implements m (p.lookup id)) (decl : Valid m)
    (pre : m.spec.pre m.guards (enter s))
    (decrease : (p.lookup caller.1).total = true →
      (p.lookup id).total = true ∧ p.order.less (id,enter s) caller)
    (usePost : ∀ t v, m.spec.post m.guards (enter s) t v → Q (resume s t v) .next) :
    wp p caller (.call id enter resume) Q s := by
  obtain ⟨req,ens⟩ := (valid_iff m).mp decl _ pre
  exact ⟨(bound.1 _).mpr req, decrease,
         fun t v post => usePost t v (ens t v ((bound.2 _ _ _).mp post))⟩

variable {p q : Program S V}

-- Replacing contracts leaves operational behaviour, including every
-- recursive call, unchanged.
theorem transfer {c : Code S V} {s t : S} {x : Flow V} {checks : Prop}
    (same : ∀ i, (p.lookup i).body = (q.lookup i).body) (r : Run p c s t x checks) :
    Run q c s t x checks := by
  induction r with
  | cut => exact .cut
  | skip => exact .skip
  | act ok => exact .act ok
  | error err => exact .error err
  | check => exact .check
  | abort => exact .abort
  | ret => exact .ret
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ a b => exact .seq a b
  | stop _ stop a => exact .stop a stop
  | yes cond _ a => exact .yes cond a
  | no cond _ a => exact .no cond a
  | repeatRound _ again _ a b => exact .repeatRound a again b
  | leave _ stop a => exact .leave a stop
  | call _ a => exact .call (by rw [← same]; exact a)
  | propagate _ stop a => exact .propagate (by rw [← same]; exact a) stop

private theorem transfer_total {c : Code S V} {s : S}
    (same : ∀ i, (p.lookup i).body = (q.lookup i).body) (term : Terminates p c s) :
    Terminates q c s := by
  have reverse := fun i => (same i).symm
  induction term with
  | skip => exact .skip
  | act ok => exact .act ok
  | check => exact .check
  | abort => exact .abort
  | ret => exact .ret
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ a b => exact .seq a (fun _ _ r => b _ _ (transfer reverse r))
  | yes cond _ a => exact .yes cond a
  | no cond _ a => exact .no cond a
  | loop _ _ a b => exact .loop a (fun _ _ _ r => b _ _ _ (transfer reverse r))
  | call _ a => exact .call (by rw [← same]; exact a)

def publish (p : Program S V) (api : Nat → Option (Method S V)) : Program S V :=
  { p with lookup := fun i =>
    let f := p.lookup i
    match api i with
    | none => f
    | some m => {f with pre := m.spec.pre m.guards, post := m.spec.post m.guards} }

/-- Publish any set of checked methods under their trait specifications.
The termination flag and the call order stay unchanged. -/
theorem lift (ok : Correct p) (api : Nat → Option (Method S V))
    (checked : ∀ i m, api i = some m → Implements m (p.lookup i) ∧ Valid m) :
    Correct (publish p api) := by
  let advertised := publish p api
  have same : ∀ i, (p.lookup i).body = (advertised.lookup i).body := by
    intro i
    cases h : api i <;> simp [advertised, publish, h]
  have adapt : ∀ i s, (advertised.lookup i).pre s →
      (p.lookup i).pre s ∧
      ∀ t v, (p.lookup i).post s t v → (advertised.lookup i).post s t v := by
    intro i s
    cases h : api i with
    | none => simp [advertised,publish,h]
    | some m =>
      obtain ⟨bound,decl⟩ := checked i m h
      simp only [advertised, publish, h]
      intro pre
      obtain ⟨req,ens⟩ := (valid_iff m).mp decl s pre
      exact ⟨(bound.1 _).mpr req,fun t v post => ens t v ((bound.2 _ _ _).mp post)⟩
  constructor
  · intro i s pre t x g r
    obtain ⟨req,ens⟩ := adapt i s pre
    rw [← same] at r
    obtain ⟨checks,flow⟩ := ok.safe i s req t x g (transfer (fun j => (same j).symm) r)
    refine ⟨checks,flow.imp_right ?_⟩
    rintro ⟨v,eq,post⟩
    exact ⟨v,eq,ens t v post⟩
  · intro i s pre total
    obtain ⟨req,ens⟩ := adapt i s pre
    have flag : (p.lookup i).total = true := by
      cases h : api i <;> simpa [publish,h] using total
    obtain ⟨term,t,v,g,r,checks,post⟩ := ok.total i s req flag
    rw [← same]
    exact ⟨transfer_total same term, t,v,g,transfer same r,checks,ens t v post⟩

theorem inherited (g : Guards S V) (c : Contract S V) :
    generate ⟨g,c,none⟩ = [] ∧ Refines g c c :=
  ⟨rfl, fun _ pre => ⟨pre,fun _ _ post => post⟩⟩

-- A state is a slice length. Its length and the numeric result are
-- independently bounded by the signature. A legal implementation can
-- accept more inputs and make a stronger promise than the trait.
private def bounded : Guards Nat Nat :=
  ⟨(· ≤ 10), (· ≤ 10), (· ≤ 10), fun n => [n]⟩

private def guarded : Method Nat Nat :=
  ⟨bounded,
   ⟨[fun n => 1 ≤ n], [fun n t v => t = n ∧ t ≤ 10 ∧ v ≤ 10 ∧ 1 ≤ v]⟩,
   some ⟨[fun n => n ≤ 10], [fun n _ v => v = n]⟩⟩

theorem guarded_valid : Valid guarded := by
  rw [valid_iff]
  simp [Refines,guarded,bounded,Method.impl,Contract.pre,Contract.post,Guards.outcome]
  intro s fit positive
  refine ⟨fit,?_⟩
  rintro t v vr tr rfl rfl
  exact ⟨⟨vr,tr,rfl⟩,rfl,tr,vr,positive⟩

private def identitySpec : Contract Nat Nat :=
  ⟨[], [fun n _ v => v = n]⟩

private def stronger : Method Nat Nat :=
  ⟨bounded, identitySpec, some ⟨[fun n => 0 < n], identitySpec.outputs⟩⟩

theorem stronger_rejected : ¬ Valid stronger := by
  intro ok
  have bad : 0 < (0 : Nat) :=
    ok (.input (fun n => 0 < n)) (by simp [generate,stronger]) 0
      (by simp [Contract.pre,stronger,bounded,identitySpec])
  omega

private def weaker : Method Nat Nat :=
  ⟨bounded, identitySpec, some ⟨[], []⟩⟩

-- The function always returns its input, yet the advertised postcondition
-- permits the outcome (entry 0, final 0, result 1). Refinement must fail.
theorem weaker_rejected : ¬ Valid weaker := by
  intro ok
  have bad : (1 : Nat) = 0 :=
    ok (.output (fun n _ v => v = n)) (by simp [generate,weaker,identitySpec]) 0 0 1
      (by simp [Contract.pre,weaker,bounded,identitySpec])
      (by simp [Contract.post,Method.impl,Guards.outcome,weaker,bounded])
  contradiction

private def identityProgram (m : Method Nat Nat) : Program Nat Nat :=
  ⟨fun _ => ⟨.ret id, m.impl.pre m.guards, m.impl.post m.guards, true⟩,
    measureOrder Prod.snd⟩

theorem body_alone_insufficient :
    Correct (identityProgram weaker) ∧ Implements weaker ((identityProgram weaker).lookup 0) ∧
    ¬ Valid weaker := by
  refine ⟨sound ?_,⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩,weaker_rejected⟩
  simp [AllGoals,identityProgram,weaker,Method.impl,wp,returns,
    Contract.pre,Contract.post,Guards.outcome,bounded]

theorem guarded_correct :
    Correct (publish (identityProgram guarded) (fun _ => some guarded)) := by
  refine lift (sound ?_) _ ?_
  · simp [AllGoals,identityProgram,guarded,Method.impl,wp,returns,
      Contract.pre,Contract.post,Guards.outcome,bounded]
  · intro i m h
    cases h
    exact ⟨⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,guarded_valid⟩

end Makoto.S1.Refinement
