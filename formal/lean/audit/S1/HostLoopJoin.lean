import HostPendingHead
import DataGoalWhile

/-! A normal loop round in the host walk. Entry and every back edge
    establish the same invariant. The false edge supplies the actual
    checked continuation. Early returns need no back edge. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {head body tail : Block}
  {s : Store} {cond : Schema.Operand} {site : Nat} {sp : Schema.Span} {hints : Bool}
  {invs : List Clause} {dec : List Spec} {R : Store → Prop}

private theorem retained [Meaning] {changed : List Nat} {keeps : Nat → Bool} {σ top rest : Sym}
    {cur : List (Option Term)} {xs : List Var} {n : Nat} {vers vers' : List Nat}
    (sliced : Goal.cut f changed keeps σ.cur 0 n vers = some (cur,xs,vers'))
    (curTop : top.cur = cur) (returns : returnsTo changed top rest = true) :
    ∀ l t, σ.at l = some t →
      if changed.contains l then keeps l = true → (rest.at l).isSome = true else rest.at l = some t := by
  intro l t at'
  have cutAt := cutKeeps sliced (Option.join_eq_some_iff.mp at')
  rw [Nat.zero_add] at cutAt
  simp only [returnsTo,Bool.and_eq_true,List.all_eq_true] at returns
  have there := returns.2
  rw [curTop] at there
  split <;> rename_i hit
  · rw [if_pos hit] at cutAt
    intro keep
    obtain ⟨u,place⟩ := cutAt keep
    have lt := (List.getElem?_eq_some_iff.mp place).choose
    have got := there l (List.mem_range.mpr lt)
    rw [show top.at l = some u by simp [Sym.at,curTop,place]] at got
    simp only [if_pos hit] at got
    exact got
  · rw [if_neg hit] at cutAt
    have lt := (List.getElem?_eq_some_iff.mp cutAt).choose
    have got := there l (List.mem_range.mpr lt)
    rw [show top.at l = some t by simp [Sym.at,curTop,cutAt]] at got
    simp only [if_neg hit] at got
    simpa using got

variable [Meaning]

theorem Pending.afterNormal {code : Block} {S : Store → Prop}
    (left : Pending p f args code s R) (next : ∀ t, R t → S t) :
    Pending p f args code s S := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,gen,good,holds,base,done⟩ := left
  exact ⟨entry,n,vers,σ,o,ρ,ℓ,gen,good,holds,base,
    fun τ eq t ρ' same state => next t (done τ eq t ρ' same state)⟩

/-- At each normal fallthrough, a finite function decreases the original
    tuple of measures. An open-ended loop still restores the invariant. -/
def LoopPlan (p : Schema.Program) (f : Func) (args : List Full.Value)
    (head : Block) (cond : Schema.Operand) (dec : List Spec) (body tail : Block)
    (s : Store) (R : Store → Prop) : Prop :=
  ∃ I : List Int → Store → Prop,
    (∃ ℓ ρ σ ms, Holds p f ℓ ρ σ s ∧ I ms s ∧
      (f.mayDiverge = false →
        ms = dec.map fun e => (mean p (σ.view p ρ (Goal.inputs args)) e).num)) ∧
    ∀ ms u, I ms u → Pending p f args head u (fun t =>
      Goal.stays cond = true ∧ ∀ v : Bool, Full.readOperand t cond = some (Full.bit v,t) →
        if v then Pending p f args body t (fun z =>
          ∃ ns, (f.mayDiverge = false → Goal.Less ns ms) ∧ I ns z)
        else Pending p f args tail t R)

private theorem round {entry : List (Option Term)} {c : Nat} {vers changed : List Nat}
    {keeps : Nat → Bool} {σ : Sym} {ρ : Valuation} {ℓ : Nat → Nat} {o : Goal.Out}
    (old : σ.low c = true)
    (gen : Goal.loop p f entry site (HostQuestions.block p f entry none head)
      cond invs dec (HostQuestions.block p f entry none body) changed keeps c vers σ = some o)
    (good : Sound p true o.goals) (h : Holds p f ℓ ρ σ s)
    (base : Base p entry (Goal.inputs args) c ρ c)
    (done : ∀ τ, o.next = some τ → ∀ t ρ', Agree c ρ ρ' → Holds p f ℓ ρ' τ t →
      Pending p f args tail t R) :
    LoopPlan p f args head cond dec body tail s R := by
  simp only [Goal.loop,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true] at gen
  obtain ⟨⟨first,σ1⟩,est,⟨cur,xs,vers1⟩,sliced,ws,known,⟨ds,top⟩,begun,
    ⟨ms,ts⟩,meas,_,⟨_,lowOld⟩,a,okA,_,_,rest⟩ := gen
  dsimp only at begun meas lowOld okA rest
  have parts : Sound p true first ∧ Sound p true a.goals := by
    cases eq : a.next <;> rw [eq] at rest
    · simp only [Option.pure_def,Option.some.injEq] at rest
      subst o
      exact ⟨good.left.left.left,good.right⟩
    · simp only [Option.bind_eq_some_iff,Static.guarded,
        Option.pure_def,Option.some.injEq] at rest
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := rest
      exact ⟨good.left.left.left.left.left,good.left.left.right⟩
  let I := fun ns u => ∃ ρt, Agree c ρ ρt ∧ Holds p f ℓ ρt top u ∧ numbers p ρt ts = ns
  have evaluate : ∀ ρ' w, Shows p ρ' (top.env entry) w → f.mayDiverge = false →
      numbers p ρ' ts = dec.map fun e => (mean p w e).num := by
    intro ρ' w shows finite
    simp only [ranking,finite,Bool.false_eq_true,if_false] at meas
    have values := congrArg (List.map Image.num) (measured meas shows)
    simpa only [numbers,List.map_map,Function.comp_def] using values
  refine ⟨I,?_,?_⟩
  · obtain ⟨_,_,inv⟩ := established est (by simp) parts.1 h.fine h.facts
    obtain ⟨ρt,ag,ht,shown⟩ := enters sliced known begun old h.facts .refl base.past h h.long
      (fun l t at' => by split <;> simp [at']) inv
    exact ⟨ℓ,ρ,σ,_,h,⟨ρt,ag,ht,rfl⟩,evaluate _ _ shown⟩
  rintro _ u ⟨ρt,ag,ht,rfl⟩
  refine ⟨_,_,_,_,_,_,_,okA,parts.2,ht,base.move ag (Nat.le_add_right _ _),?_⟩
  intro τ eq t ρh agh hh
  rw [eq] at rest
  simp only [Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at rest
  obtain ⟨e,read,_,stay,_,_,b,okB,gs,edges,⟨away,i,vers2⟩,left,rfl⟩ := rest
  have agH : Agree c ρ ρh := ag.trans (agh.less (by omega))
  refine ⟨stay,?_⟩
  intro v bit
  have run : Full.branch t cond = .ok {data := t,advice := {condition := v}} := by
    rw [Full.branch,bit]
    rfl
  obtain ⟨q,same,val⟩ := Goal.branched hh.sim read stay run
  have : v = q := by cases same; rfl
  subst q
  cases v with
  | false =>
    obtain ⟨ρ',more,holds⟩ := leaves left (i := 0) rfl (hh.learn (noHolds.mpr val)) hh.facts
    exact done away rfl t ρ' (agH.trans (more.less (by omega))) holds
  | true =>
    refine ⟨_,_,_,_,_,_,_,okB,good.left.right,hh.learn (yesHolds.mpr val),
      base.move agH (by omega),?_⟩
    intro σb endBody u' ρb agb hb
    have agB : Agree c ρ ρb := agH.trans (agb.less (by omega))
    obtain ⟨hs,made,sub⟩ := edge edges (x := (site,σb))
      (List.mem_append_right _ (List.mem_map_of_mem (by simp [endBody])))
    have size : ts.length = dec.length ∨ f.mayDiverge = true := by
      unfold ranking at meas
      cases div : f.mayDiverge with
      | true => exact .inr rfl
      | false => rw [div] at meas; exact .inl (measuredLength meas)
    obtain ⟨returns,inv,less⟩ := Goal.returned (tot := !f.mayDiverge) made
      (fun g m _ => good.right g (sub g m) (.inl rfl)) (by simp) size hb (base.past _ agB)
    obtain ⟨ρ',more,holds,shown⟩ := enters sliced known begun old h.facts agB base.past hb h.long
      (retained sliced (supposeCur begun) returns) inv
    refine ⟨_,?_,ρ',agB.trans more,holds,rfl⟩
    intro finite
    have keep : numbers p ρb ts = numbers p ρt ts := by
      refine List.map_congr_left fun z mem => ?_
      have low := List.all_eq_true.mp lowOld z mem
      exact congrArg Image.num (Term.sameVal low (agh.trans (agb.less (by omega)))).symm
    rw [evaluate _ _ shown finite,← keep]
    exact less (by simp [finite])

theorem loopPlan
    (left : Pending p f args (⟨.While head cond invs dec body hints,site,sp⟩::tail) s R) :
    LoopPlan p f args head cond dec body tail s R := by
  obtain ⟨entry,c,vers,σ,o,ρ,ℓ,step,good,h,base,done⟩ := left.headStep
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  rename_i old
  rw [HostQuestions.action] at step
  exact round old step good h base done

theorem loopJoin
    (left : Pending p f args (⟨.While head cond invs dec body hints,site,sp⟩::tail) s R) :
    ∃ I : Store → Prop, I s ∧ ∀ u, I u → Pending p f args head u (fun t =>
      Goal.stays cond = true ∧ ∀ v : Bool, Full.readOperand t cond = some (Full.bit v,t) →
        if v then Pending p f args body t I else Pending p f args tail t R) := by
  obtain ⟨I,⟨_,_,_,ms,_,start,_⟩,advance⟩ := loopPlan left
  refine ⟨fun t => ∃ ns, I ns t,⟨ms,start⟩,?_⟩
  rintro t ⟨ns,h⟩
  apply (advance ns t h).afterNormal
  rintro z ⟨stay,step⟩
  refine ⟨stay,?_⟩
  intro v read
  have chosen := step v read
  cases v
  · exact chosen
  · simp only [if_true] at chosen ⊢
    exact chosen.afterNormal fun _ ⟨ks,_,holds⟩ => ⟨ks,holds⟩

theorem loopJoinTest
    (left : Pending p f args (⟨.While head cond invs dec body hints,site,sp⟩::tail) s R) :
    ∃ Top Test : Store → Prop, Top s ∧ (∀ u, Top u → Pending p f args head u Test) ∧
      (∀ t, Test t → Goal.stays cond = true ∧ ∀ v : Bool,
        Full.readOperand t cond = some (Full.bit v,t) →
        if v then Pending p f args body t Top else Pending p f args tail t R) := by
  obtain ⟨top,start,step⟩ := loopJoin left
  exact ⟨top,_,start,step,fun _ h => h⟩

#print axioms loopPlan
#print axioms loopJoin
#print axioms loopJoinTest
end Makoto.S1.HostLive.StaticFlow.Wrapper
