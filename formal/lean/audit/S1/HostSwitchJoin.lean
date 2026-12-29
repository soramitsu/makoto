import HostPendingHead
import DataGoalSwitch

/-! A decoded switch uses the first matching pattern. Establish its bindings
    in the host walk and propagate a normal exit through the guarded join. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {as : List SwitchArm}

section
variable {entry : List (Option Term)} {ty : Schema.Ty} {a : Term} {σ : Sym}
  {n : Nat} {vers : List Nat} {original : Option Func}

private theorem hostTests {ts : List Term} {y : Fork} (ok : HostQuestions.arms p f entry original ty a σ as ts n vers = some y) :
    ∀ b ∈ y.arms, ∃ j : Nat, ts[j]? = some b.test := by
  induction as generalizing ts n vers y with
  | nil => cases ok; simp
  | cons z as ih =>
    obtain ⟨pat,body⟩ := z
    cases ts with
    | nil => simp [HostQuestions.arms] at ok
    | cons t ts =>
      simp only [HostQuestions.arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,x,_,y',rest,rfl⟩ := ok
      intro b member
      rcases List.mem_append.mp member with member | member
      · simp only [List.mem_map] at member
        obtain ⟨_,_,rfl⟩ := member
        exact ⟨0,rfl⟩
      · obtain ⟨j,at'⟩ := ih rest b member
        exact ⟨j+1,by simpa using at'⟩

/-- What arm `i` of a `Switch` adds to the outcome of all arms. -/
private theorem hostArm {arm : SwitchArm} {ts : List Term} {y : Fork} {i : Nat} (ok : HostQuestions.arms p f entry original ty a σ as ts n vers = some y)
    (at' : as[i]? = some arm) : ∃ t c vers1 τ m vers2 x, ts[i]? = some t ∧ n ≤ c ∧
      enterArm p f ty a c vers1 (σ.assume t) arm.pattern = some (τ,m,vers2) ∧ HostQuestions.block p f entry original arm.body (c+m) vers2 τ = some x ∧
      (∀ g ∈ x.goals, g ∈ y.goals) ∧
      (∀ τ', x.next = some τ' → Arm.mk t (σ.facts.length+1) τ' ∈ y.arms) ∧
      ∀ b ∈ y.arms, (∃ τ', x.next = some τ' ∧ b = Arm.mk t (σ.facts.length+1) τ') ∨ ∃ (j : Nat) (t' : Term), j ≠ i ∧ ts[j]? = some t' ∧
        b.test = t' := by
  induction as generalizing ts n vers y i with
  | nil => simp at at'
  | cons z as ih =>
    obtain ⟨pat,body⟩ := z
    cases ts with
    | nil => simp [HostQuestions.arms] at ok
    | cons t ts =>
      simp only [HostQuestions.arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨τ,m,vers2⟩,start,x,run,y',rest,rfl⟩ := ok
      have here : ∀ b ∈ x.next.toList.map (Arm.mk t (σ.facts.length+1)), ∃ τ', x.next = some τ' ∧ b = Arm.mk t (σ.facts.length+1) τ' := by
        intro b member
        simp only [List.mem_map,Option.mem_toList] at member
        obtain ⟨τ',eq,rfl⟩ := member
        exact ⟨τ',eq,rfl⟩
      cases i with
      | zero =>
        cases at'
        refine ⟨t,n,vers,τ,m,vers2,x,rfl,Nat.le_refl _,start,run,fun g h => List.mem_append_left _ h,
          fun τ' eq => List.mem_append_left _ (by simp [eq]),fun b member => ?_⟩
        rcases List.mem_append.mp member with member | member
        · exact .inl (here b member)
        · obtain ⟨j,at'⟩ := hostTests rest b member
          exact .inr ⟨j+1,_,by omega,at',rfl⟩
      | succ i =>
        obtain ⟨t',c,v1,τ1,m1,v2,x1,at1,le,start1,run1,goals,ends,only⟩ := ih rest (by simpa using at')
        refine ⟨t',c,v1,τ1,m1,v2,x1,by simpa using at1,by omega,start1,run1,fun g h => List.mem_append_right _ (goals g h),
          fun τ' eq => List.mem_append_right _ (ends τ' eq),fun b member => ?_⟩
        rcases List.mem_append.mp member with member | member
        · obtain ⟨τ',_,rfl⟩ := here b member
          exact .inr ⟨0,t,by omega,rfl,rfl⟩
        · rcases only b member with one | ⟨j,t2,ne,at2,eq⟩
          · exact .inl one
          · exact .inr ⟨j+1,t2,by omega,by simpa using at2,eq⟩

end

variable [Meaning] {args : List Full.Value} {o : Schema.Operand} {tail : Block}
  {site : Nat} {sp : Schema.Span} {s : Store} {d : Full.Change} {R : Store → Prop}

theorem switchJoin
    (left : Pending p f args (⟨.Switch o as,site,sp⟩::tail) s R)
    (ran : Full.select s o (as.map (·.pattern)) = .ok d)
    (shape : Full.typed p f d.data = true) :
    ∃ i arm, d.advice.arm = i ∧ as[i]? = some arm ∧
      Pending p f args arm.body d.data (fun t => Pending p f args tail t R) := by
  obtain ⟨entry,c,vers,σ,out,ρ,ℓ,step,good,h,base,done⟩ := left.headStep
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  rename_i old
  simp only [HostQuestions.action,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at step
  obtain ⟨a,known,ty,type,_,order,ts,tests,y,okA,⟨next,j,vers1⟩,meet,rfl⟩ := step
  have old' : (σ.moved [o]).low c = true := movedLow old
  have facts : ∀ g ∈ (σ.moved [o]).facts, g.holds p ρ := by rw [movedFacts]; exact h.facts
  simp only [Full.select,bindOk,mustOk,pureOk,Prod.exists] at ran
  obtain ⟨v,t,read,i,ps,chosen,u,bound,rfl⟩ := ran
  obtain ⟨arm,here,yes,split,before⟩ := Full.quiet chosen
  have fit := readFit h.sim known type read
  have seen := (readSees h.sim known .refl read).1
  have typed := readHas h.shape .refl type read
  have low := operandLow old known
  obtain ⟨t0,c',v1,τ,m,v2,x,at1,le,start,run,goals,ends,only⟩ := hostArm okA here
  have pick : ∀ ρ1, Agree c ρ ρ1 → t0.holds p ρ1 ∧
      ∀ (j : Nat) t, ts[j]? = some t → t.holds p ρ1 → j = i := by
    intro ρ1 same
    have keep := Term.sameVal (p := p) low same
    have := picks (i := i) (q := arm.pattern) tests order (by simp) (by simp [here]) yes
      (fun e r lt at' => by
        obtain ⟨prior,there,no⟩ := before e lt
        simp only [List.getElem?_map,there,Option.map_some,Option.some.injEq] at at'
        subst at'; exact no) (keep ▸ fit) (keep ▸ seen) typed
    exact ⟨this.1 t0 at1,this.2⟩
  obtain ⟨ρ1,agree1,fine1,facts1,sim1,long1⟩ := Goal.arrival
    (s := {t with retired := lost ps ++ t.retired}) start h.fine (fun g inside => by
      rcases List.mem_append.mp inside with inside | inside
      · exact facts g inside
      · cases List.mem_singleton.mp inside; exact (pick ρ .refl).1)
    (readMoves h.sim read).1 (movedLong h.long) seen typed yes split bound
  have same := agree1.less le
  have enough : c ≤ c'+m := by omega
  refine ⟨i,arm,rfl,here,_,_,_,_,_,ρ1,ℓ,run,fun g inside kind => good g (goals g inside) kind,
    ⟨fine1,facts1,sim1,shape,long1⟩,base.move same enough,?_⟩
  intro τ' at' s' ρ2 later h'
  have keep := same.trans (later.less enough)
  obtain ⟨yes',only'⟩ := pick ρ2 keep
  obtain ⟨τ2,ρ3,found,more,h2⟩ := Goal.arrive meet
    (arm := Arm.mk t0 _ τ') (ends τ' at') h' (factsMove old' keep facts) yes'
    (fun b member yes => by
      rcases only b member with ⟨_,eq,rfl⟩ | ⟨j,t',ne,at2,eq⟩
      · rw [at'] at eq; cases eq; rfl
      · exact (ne (only' j t' at2 (eq ▸ yes))).elim)
  exact done τ2 found s' ρ3 (keep.trans (more.less (Nat.le_add_right _ _))) h2

#print axioms switchJoin
end Makoto.S1.HostLive.StaticFlow.Wrapper
