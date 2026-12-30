import DataErasedBranch

/-! A switch generator parameterized by verified walks for its arms.
    Tests, payload binding, and joins follow DataGoalSwitch. The same
    walk can justify an arm before and after static projection. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7700000
set_option maxRecDepth 8192

def alternatives (p : Program) (f : Func) (ty : Ty) (a : Term) (σ : Sym) :
    List Pattern → List ArmWalk → List Term → Nat → List Nat → Option Fork
  | [],[],_,_,vers => some {vers}
  | pat::ps,walk::ws,t::ts,n,vers => do
    let (τ,m,vers) ← enterArm p f ty a n vers (σ.assume t) pat
    let x ← walk (n+m) vers τ
    let y ← alternatives p f ty a σ ps ws ts (n+m+x.used) x.vers
    return ⟨x.next.toList.map (Arm.mk t (σ.facts.length+1)) ++ y.arms,x.exits ++ y.exits,x.goals ++ y.goals,
      m+x.used+y.used,y.vers⟩
  | _,_,_,_,_ => none

def switchAt (p : Program) (f : Func) (o : Operand) (ps : List Pattern) (ws : List ArmWalk) : ArmWalk :=
  fun n vers σ => if σ.low n then do
    let a ← operand σ o
    let ty ← tyOf f o
    guard (orderly ps)
    let ts ← armTests p ty a [] ps
    let b ← alternatives p f ty a (σ.moved [o]) ps ws ts n vers
    let (next,k,vers) ← Goal.joined f (n+b.used) b.vers (σ.moved [o]) b.arms
    return ⟨next,b.exits,b.goals,b.used+k,vers⟩
  else none

variable {p : Program} {f : Func} {n site : Nat} {a : Term} {ty : Ty}
    {vers : List Nat} {σ : Sym} {span : Span} {o : Operand} {as : List SwitchArm}
    {ps : List Pattern} {ws : List ArmWalk}

theorem fromTests {ts : List Term} {y : Fork} (ok : alternatives p f ty a σ ps ws ts n vers = some y) :
    ∀ b ∈ y.arms, ∃ j : Nat, ts[j]? = some b.test := by
  induction ps generalizing ws ts n vers y with
  | nil => cases ws <;> simp [alternatives] at ok;cases ok;simp
  | cons pat rest ih =>
    cases ws with
    | nil => simp [alternatives] at ok
    | cons walk ws =>
      cases ts with
      | nil => simp [alternatives] at ok
      | cons t ts =>
        simp only [alternatives,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,_,x,_,y',rest,rfl⟩ := ok
        intro b member
        rcases List.mem_append.mp member with member | member
        · simp only [List.mem_map] at member
          obtain ⟨_,_,rfl⟩ := member
          exact ⟨0,rfl⟩
        · obtain ⟨j,at'⟩ := ih rest b member
          exact ⟨j+1,by simpa using at'⟩

/-- What arm `i` of a `Switch` adds to the outcome of all arms. -/
theorem atArm {pat : Pattern} {ts : List Term} {y : Fork} {i : Nat} (ok : alternatives p f ty a σ ps ws ts n vers = some y)
    (at' : ps[i]? = some pat) : ∃ walk t c vers1 τ m vers2 x, ws[i]? = some walk ∧ ts[i]? = some t ∧ n ≤ c ∧
      enterArm p f ty a c vers1 (σ.assume t) pat = some (τ,m,vers2) ∧ walk (c+m) vers2 τ = some x ∧
      (∀ g ∈ x.goals, g ∈ y.goals) ∧ (∀ e ∈ x.exits, e ∈ y.exits) ∧
      (∀ τ', x.next = some τ' → Arm.mk t (σ.facts.length+1) τ' ∈ y.arms) ∧
      ∀ b ∈ y.arms, (∃ τ', x.next = some τ' ∧ b = Arm.mk t (σ.facts.length+1) τ') ∨ ∃ (j : Nat) (t' : Term), j ≠ i ∧ ts[j]? = some t' ∧
        b.test = t' := by
  induction ps generalizing ws ts n vers y i with
  | nil => simp at at'
  | cons pat rest ih =>
    cases ws with
    | nil => simp [alternatives] at ok
    | cons walk ws =>
      cases ts with
      | nil => simp [alternatives] at ok
      | cons t ts =>
        simp only [alternatives,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨⟨τ,m,vers2⟩,start,x,run,y',rest,rfl⟩ := ok
        have here : ∀ b ∈ x.next.toList.map (Arm.mk t (σ.facts.length+1)), ∃ τ', x.next = some τ' ∧ b = Arm.mk t (σ.facts.length+1) τ' := by
          intro b member
          simp only [List.mem_map,Option.mem_toList] at member
          obtain ⟨τ',eq,rfl⟩ := member
          exact ⟨τ',eq,rfl⟩
        cases i with
        | zero =>
          cases at'
          refine ⟨walk,t,n,vers,τ,m,vers2,x,rfl,rfl,Nat.le_refl _,start,run,fun g h => List.mem_append_left _ h,
            fun g h => List.mem_append_left _ h,fun τ' eq => List.mem_append_left _ (by simp [eq]),fun b member => ?_⟩
          rcases List.mem_append.mp member with member | member
          · exact .inl (here b member)
          · obtain ⟨j,at'⟩ := fromTests rest b member
            exact .inr ⟨j+1,_,by omega,at',rfl⟩
        | succ i =>
          obtain ⟨runAt,t',c,v1,τ1,m1,v2,x1,whereAt,at1,le,start1,run1,goals,exits,ends,only⟩ := ih rest (by simpa using at')
          refine ⟨runAt,t',c,v1,τ1,m1,v2,x1,by simpa using whereAt,by simpa using at1,by omega,start1,run1,fun g h => List.mem_append_right _ (goals g h),
            fun g h => List.mem_append_right _ (exits g h),fun τ' eq => List.mem_append_right _ (ends τ' eq),fun b member => ?_⟩
          rcases List.mem_append.mp member with member | member
          · obtain ⟨τ',_,rfl⟩ := here b member
            exact .inr ⟨0,t,by omega,rfl,rfl⟩
          · rcases only b member with one | ⟨j,t2,ne,at2,eq⟩
            · exact .inl one
            · exact .inr ⟨j+1,t2,by omega,by simpa using at2,eq⟩

variable [Meaning] {Q : Store → Value → Prop} {L : Logic p f Q}
    {entry : List (Option Term)} {ini : Nat → Image}

theorem switchArms (each : ∀ (i : Nat) arm walk, as[i]? = some arm → ws[i]? = some walk →
    Runs L entry ini arm.body walk) :
    Steps L entry ini ⟨.Switch o as,site,span⟩ (switchAt p f o (as.map (·.pattern)) ws) := by
  intro c vers σ out N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands
  simp only [switchAt] at ok
  split at ok <;> try contradiction
  rename_i old
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨a,known,ty,type,_,order,ts,tests,y,okA,⟨next',j,vers1⟩,meet,rfl⟩ := ok
  have old' : (σ.moved [o]).low c = true := movedLow old
  have facts : ∀ g ∈ (σ.moved [o]).facts, g.holds p ρ := by rw [movedFacts]; exact h.facts
  refine instruct found (by simp) (fun e bad real => real.1 (selectInvalid bad)) (fun d ran _ shape => ?_) (fun d v ran some => ?_)
  · simp only [Calls.inside,Full.perform,select,bindOk,mustOk,pureOk,Prod.exists] at ran
    obtain ⟨v,t,read,i,ps,chosen,u,bound,rfl⟩ := ran
    obtain ⟨arm,here,yes,split,before⟩ := Full.quiet chosen
    have fit := readFit h.sim known type read
    have seen := (readSees h.sim known .refl read).1
    have typed := readHas h.shape .refl type read
    have low := operandLow old known
    have pat : (as.map (·.pattern))[i]? = some arm.pattern := by simp [here]
    obtain ⟨walk,t0,c',v1,τ,m,v2,x,step,at1,le,start,run,goals,exits,ends,only⟩ := atArm okA pat
    have pick : ∀ ρ1, Agree c ρ ρ1 → t0.holds p ρ1 ∧ ∀ (j : Nat) t, ts[j]? = some t → t.holds p ρ1 → j = i := by
      intro ρ1 same
      have keep := Term.sameVal (p := p) low same
      have := picks (i := i) (q := arm.pattern) tests order (by simp) (by simp [here]) yes (fun e r lt at' => by
        obtain ⟨prior,there,no⟩ := before e lt
        simp only [List.getElem?_map,there,Option.map_some,Option.some.injEq] at at'
        subst at'; exact no) (keep ▸ fit) (keep ▸ seen) typed
      exact ⟨this.1 t0 at1,this.2⟩
    obtain ⟨ρ1,agree1,fine1,facts1,sim1,long1⟩ := arrival (s := {t with retired := lost ps ++ t.retired}) start h.fine (fun g inside => by
        rcases List.mem_append.mp inside with inside | inside
        · exact facts g inside
        · cases List.mem_singleton.mp inside; exact (pick ρ .refl).1)
      (readMoves h.sim read).1 (movedLong h.long) seen typed yes split bound
    refine ⟨.block (machine.start arm.body)::.block next::k,by simp [plan,here,after],fun n' le' => ?_⟩
    refine each i arm walk here step (c'+m) v2 τ x c ρ run (fun g inside kind => good g (goals g inside) kind)
      ⟨by omega,(base.move agree (Nat.le_refl c)).past⟩ (machine.start arm.body) (machine.init arm.body) n' u _
      ⟨ρ1,agree1.less le,fine1,facts1,sim1,shape,long1⟩ fun n'' le'' => ⟨?_,?_⟩
    · rintro τ' at' s' ⟨ρ2,same,h'⟩
      obtain ⟨yes',only'⟩ := pick ρ2 same
      obtain ⟨τ2,ρ3,rfl,more,h2⟩ := arrive meet (arm := Arm.mk t0 _ τ') (ends τ' at') h' (factsMove old' same facts) yes'
        (fun b member yes => by
          rcases only b member with ⟨_,eq,rfl⟩ | ⟨j,t',ne,at2,eq⟩
          · rw [at'] at eq; cases eq; rfl
          · exact (ne (only' j t' at2 (eq ▸ yes))).elim)
      exact (lands n'' (by omega)).next τ2 rfl s' ⟨ρ3,agree.trans ((same.trans (more.less (by omega))).less base.le),h2⟩
    · intro e inside
      obtain ⟨k',out,all⟩ := (lands n'' (by omega)).exits e (exits e inside)
      exact ⟨k',out,fun s' m => all s' (m.lift agree base.le)⟩
  · simp only [Calls.inside,Full.perform,select,bindOk,mustOk,pureOk,Prod.exists] at ran
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ran
    contradiction

#print axioms fromTests
#print axioms atArm
#print axioms switchArms
end Makoto.S1.Raw.Full.Goal.Erased
