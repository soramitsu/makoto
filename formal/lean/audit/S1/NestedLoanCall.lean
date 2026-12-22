import NestedLoanTyped

/-! The rules-2 call theorem for a prepared mixed argument list. The
caller executes the loan site after staging by-value operands, so moved
slots are already absent and the seed contains the staged formals.
The callee contract need say nothing about write-back in the caller. -/
namespace Makoto.S1.Loans.Nested

abbrev Environment := Program (Option Frame) Value
abbrev Caller := Nat × Option Frame

def site (plan : Mixed.Plan) (seed : Frame) (fault : Fault) : Site where
  id := plan.id
  seed := fun _ => seed
  loans := plan.loans
  dst := plan.dst
  fault := fault

structure Contract (env : Environment) (caller : Caller) (ctx : Context)
    (plan : Mixed.Plan) (entry : Frame) : Prop where
  pre : (env.lookup plan.id).pre (some entry)
  decreases : (env.lookup caller.1).total = true →
    (env.lookup plan.id).total = true ∧ env.order.less (plan.id, some entry) caller
  replies : ∀ out v, (env.lookup plan.id).post (some entry) out v →
    ∃ frame, out = some frame ∧ Replies plan.loans entry frame ∧ ctx.answers plan.loans frame

def Returned (env : Environment) (ctx : Context) (plan : Mixed.Plan)
    (s entry final : Frame) : Prop :=
  ∃ out v t, (env.lookup plan.id).post (some entry) (some out) v ∧
    Completed plan s (Mixed.caller s plan) entry out v t ∧
    final = Mixed.result plan t v ∧ ctx.valid final ∧
    ∀ l ∈ plan.loans, ctx.argument l entry

variable {env : Environment} {caller : Caller} {ctx : Context}
  {plan : Mixed.Plan} {s entry seed : Frame} {fault : Fault}

/-- The seed is produced by the real by-value staging operation.
The site reads from the caller after moves. -/
theorem setup (ready : Mixed.Ready s plan) (fault : Fault) :
    ∃ entry seed, Mixed.Bound s plan entry ∧
      Mixed.stage s plan.values (Mixed.install plan.supplied) = some (Mixed.caller s plan,seed) ∧
      Mixed.prepare s plan = some (Mixed.caller s plan,entry) ∧
      (site plan seed fault).enter (some (Mixed.caller s plan)) = some entry := by
  obtain ⟨e,prep,bound⟩ := ready.prepare
  have ok := prep
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨t,f⟩,stage,next⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,snap,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  have vacant : plan.dst.all (fun i => ((Mixed.caller s plan) i).isNone) = true := by
    cases dst : plan.dst with
    | none => rfl
    | some i =>
      have empty := (Mixed.checked_destination ready.checked i).resolve_left (fun h => h dst)
      simp [Mixed.caller,empty]
  refine ⟨e,f,bound,stage,prep,?_⟩
  simp [site,Site.enter,vacant,snap]

/-- Result typing is supplied for each admissible return value. The
derived postcondition includes all loan readbacks, protected addresses,
move invalidation and independence of the restoration order. -/
theorem goals (init : Mixed.prepare s plan = some (Mixed.caller s plan,entry))
    (entered : (site plan seed fault).enter (some (Mixed.caller s plan)) = some entry)
    (valid : ctx.valid s) (contract : Contract env caller ctx plan entry)
    (result : ∀ out v, (env.lookup plan.id).post (some entry) out v →
      ∀ i ty, plan.dst = some i → localTy ctx.caller i = some ty → Typed ctx.types ty v) :
    Goals env caller (site plan seed fault) (Mixed.caller s plan) (Returned env ctx plan s entry) := by
  refine ⟨entry,entered,contract.pre,contract.decreases,?_⟩
  intro out v post
  obtain ⟨posted,rfl,answers,types⟩ := contract.replies out v post
  obtain ⟨args,t,done,_,typed⟩ := typedFinish init answers valid types (result _ _ post)
  refine ⟨Mixed.result plan t v,?_,posted,v,t,post,done,rfl,typed,args⟩
  cases dest : plan.dst <;> simp [site,Site.resume,done.actions.restores,Mixed.result,dest]

/-- Derive both the WP and the semantic safety statement. The cut
alternative is inherited from the existing finite execution relation. -/
theorem sound (all : AllGoals env) (ready : Mixed.Ready s plan) (valid : ctx.valid s)
    (contract : ∀ e, Mixed.Bound s plan e → Contract env caller ctx plan e)
    (result : ∀ e, Mixed.Bound s plan e → ∀ out v, (env.lookup plan.id).post (some e) out v →
      ∀ i ty, plan.dst = some i → localTy ctx.caller i = some ty → Typed ctx.types ty v)
    (fault : Fault) :
    ∃ e seed, Mixed.Bound s plan e ∧
      Mixed.stage s plan.values (Mixed.install plan.supplied) = some (Mixed.caller s plan,seed) ∧
      let call := site plan seed fault
      let before := Mixed.caller s plan
      let post := fun u x => ∃ t, u = some t ∧ x = Flow.next ∧
        Returned env ctx plan s e t ∧ Preserved call before t
      wp env caller call.code post (some before) ∧
      ∀ u x g, Run env call.code (some before) u x g → g ∧ (x = .cut ∨ post u x) := by
  obtain ⟨e,f,bound,stage,init,entered⟩ := setup ready fault
  have proof := goals init entered valid (contract e bound) (result e bound)
  exact ⟨e,f,bound,stage,wp_call proof,fun _ _ _ run => call_sound all proof run⟩

end Makoto.S1.Loans.Nested
