import BorrowChain

/-! The linked program runs checked S1 commands and the mixed adapter.
The rank and admission guards justify the call rule. The adapter never
consults the admission check or the generated postcondition at runtime. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 4000000

abbrev Body := Code (Option Frame) Value
abbrev Fn := Function (Option Frame) Value

def action (i n : Nat) (cmd : Local) : Option Frame → Except Fault (Option Frame)
  | none => .error ⟨i,n,"invalid-frame",1⟩
  | some s => (execute ⟨i,n⟩ s cmd).map some

def emit (i : Nat) : Regions.Core.Locals → Body → Body
  | [],rest => rest
  | (n,cmd)::ops,rest => .seq (.act (.checked (action i n cmd))) (emit i ops rest)

def finish : Body := .ret (fun _ => .unit)

def ending (i : Nat) : Option (Nat × Mixed.Plan) → Body
  | none => finish
  | some (n,p) => .seq (p.code ⟨i,n⟩) finish

def function (d : World) (i : Nat) (f : Proc) : Fn where
  pre u := ∃ s, u = some s ∧ Admitted d i f s
  body := emit i f.setup (ending i f.tail)
  total := true
  post u w v := ∃ s t, u = some s ∧ w = some t ∧ v = .unit ∧ Result d i f s t

def missing : Fn where
  pre _ := False
  body := .abort ⟨0,0,"outside",1⟩
  total := false
  post _ _ _ := False

def program (d : World) : Environment where
  lookup i := ((d.lookup i).map (function d i)).getD missing
  order := measureOrder (fun caller => d.rank caller.1)

variable {d : World} {f child : Proc} {i n : Nat} {s t : Frame}
  {p : Mixed.Plan} {env : Environment} {caller : Caller}
  {post : Post (Option Frame) Value} {rest : Body} {code : Regions.Core.Locals}

theorem linked (ok : d.lookup i = some f) : (program d).lookup i = function d i f := by
  simp [program,ok]

theorem wpLocals (ok : Regions.Core.run i code s = some t)
    (tail : wp env caller rest post (some t)) :
    wp env caller (emit i code rest) post (some s) := by
  induction code generalizing s with
  | nil => cases ok; exact tail
  | cons a ls ih =>
    obtain ⟨site,cmd⟩ := a
    rw [Regions.Core.run] at ok
    cases h : execute ⟨i,site⟩ s cmd with
    | error => rw [h] at ok; contradiction
    | ok u =>
      rw [h] at ok
      rw [emit,wp,wp_checked]
      exact ⟨some u,by rw [action,h]; rfl,ih ok⟩

theorem wpCall (link : d.lookup p.id = some child)
    (decrease : d.rank p.id < d.rank i)
    (init : Mixed.prepare t p = some (Mixed.caller t p,arguments p t))
    (passed : Admitted d p.id child (arguments p t))
    (resume : ∀ out, Result d p.id child (arguments p t) out →
      ∃ u, Mixed.finish p (Mixed.caller t p) out .unit = some u ∧ post (some u) (.ret .unit)) :
    wp (program d) (i,some s) (ending i (some (n,p))) post (some t) := by
  have enter : p.enter (some t) = some (arguments p t) := by simp [Mixed.Plan.enter,init]
  rw [ending,wp]
  refine ⟨show (p.enter (some t)).isSome = true by rw [enter]; rfl,?_⟩
  rintro _ rfl
  change wp (program d) _ (.seq (.call p.id p.enter p.resume) _) _ (some t)
  rw [wp,wp,enter,linked link]
  refine ⟨⟨_,rfl,passed⟩,fun _ => ⟨rfl,decrease⟩,?_⟩
  rintro _ _ ⟨x,out,eq,rfl,rfl,done⟩
  cases eq
  obtain ⟨u,resumed,ok⟩ := resume out done
  have returnsOk : p.resume (some t) (some out) .unit = some u := resumed
  rw [returnsOk]
  refine ⟨rfl,?_⟩
  rintro _ rfl
  exact ok

theorem functionGoals (lookup : d.lookup i = some f) (h : Admitted d i f s) :
    wp (program d) (i,some s) (function d i f).body
      (returns (function d i f) (some s)) (some s) := by
  obtain ⟨start,n,passed⟩ := h
  have valid := start.valid
  cases n with
  | zero => contradiction
  | succ n =>
    rw [pass,lookup] at passed
    obtain ⟨ready,ok⟩ := Bool.and_eq_true_iff.mp passed
    cases initial : scan d.types f.slots f.formals f.setup s with
    | none => rw [initial] at ok; contradiction
    | some saved =>
      rw [initial] at ok
      obtain ⟨ran,typed,kept⟩ := scanned valid initial i
      apply wpLocals ran
      cases tail : f.tail with
      | none =>
        exact ⟨_,_,rfl,rfl,rfl,typed,kept.returns,.done lookup ready ran tail⟩
      | some c =>
        obtain ⟨site,plan⟩ := c
        simp only [tail] at ok
        cases target : d.lookup plan.id with
        | none => rw [target] at ok; contradiction
        | some child =>
          rw [target] at ok
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨⟨decrease,bindings⟩,protect⟩,forms⟩,covered⟩,recursive⟩ := ok
          have check := checked bindings
          have entry := check.typed typed
          have started := childStart target check entry covered recursive
          apply wpCall target decrease check.bindings.1 ⟨started,n,recursive⟩
          intro out result
          obtain ⟨t,after,preserved,res⟩ :=
            respond check typed protect result.typed (result.returns.reindex forms)
          refine ⟨t,res.orders _ (.refl _),s,t,rfl,rfl,rfl,after,kept.returns.trans preserved,?_⟩
          exact .call lookup ready ran tail target decrease check entry result.trace res

theorem allGoals (d : World) : AllGoals (program d) := by
  intro id state pre
  cases got : d.lookup id with
  | none =>
    simp [program,got,missing] at pre
  | some proc =>
    rw [linked got] at pre ⊢
    obtain ⟨s,rfl,ok⟩ := pre
    exact functionGoals got ok

theorem correct (d : World) : Makoto.S1.Correct (program d) :=
  Makoto.S1.sound (allGoals d)

/-- Unique state shared by the S1 relation and every permutation of
the separate interpreter. Shorter evaluations can only stop early. -/
def Conclusion (env : Environment) (d : World) (i : Nat) (f : Proc) (s : Frame) : Prop :=
  let code := (env.lookup i).body
  Terminates env code (some s) ∧
    ∃ t, Result d i f s t ∧
      (∃ g, Run env code (some s) (some t) (.ret .unit) g ∧ g) ∧
      (∀ out flow g, Run env code (some s) out flow g →
        g ∧ (flow = .cut ∨ out = some t ∧ flow = .ret .unit)) ∧
      (∃ depth, ∀ k ≥ depth, ∀ order, Permutes order →
        interpret d order k i s = some t) ∧
      ∀ k order u, Permutes order → interpret d order k i s = some u → u = t

theorem conclude (lookup : d.lookup i = some f) (ok : Admitted d i f s) :
    Conclusion (program d) d i f s := by
  have pre : ((program d).lookup i).pre (some s) := by rw [linked lookup]; exact ⟨_,rfl,ok⟩
  have good := correct d
  obtain ⟨term,out,v,safe,run,h,post⟩ :=
    good.total i (some s) pre (by rw [linked lookup]; rfl)
  rw [linked lookup] at post
  obtain ⟨_,t,eq,rfl,rfl,result⟩ := post
  cases eq
  refine ⟨term,t,result,⟨_,run,h⟩,?_,result.trace.replay,fun _ _ _ => result.trace.exact⟩
  intro u flow g reached
  obtain ⟨guarded,cut | ⟨w,rfl,returned⟩⟩ := good.safe i (some s) pre u flow g reached
  · exact ⟨guarded,.inl cut⟩
  rw [linked lookup] at returned
  obtain ⟨_,x,start,rfl,rfl,other⟩ := returned
  cases start
  exact ⟨guarded,.inr ⟨congrArg some (other.trace.unique result.trace),rfl⟩⟩

end Makoto.S1.Loans.Nested.Borrow
