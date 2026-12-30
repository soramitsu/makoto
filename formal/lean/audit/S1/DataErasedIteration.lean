import DataGoalWhile

/-! The loop rule for independently checked symbolic walks. Both walks
    must satisfy Runs for their respective executable blocks. This is
    the proof of Goal.loops from DataGoalWhile with the symbolic head
    and body passed as arguments, including the body at the back edge. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable [Meaning]
variable {ℓ : Nat → Nat} {p : Program} {f : Func} {Q : Store → Value → Prop}
    {L : Logic p f Q} {entry : List (Option Term)} {ini : Nat → Image}
    {ρ0 : Valuation} {σ : Sym} {s : Store} {N n c site : Nat} {vers changed : List Nat}
    {k : Spine Window} {cond : Operand} {span : Span} {invs : List Clause} {dec : List Spec}

theorem loopsBy {w next : Window} {head body : List Stmt} {hints : Bool} {o : Out} {keeps : Nat → Bool}
    {startBody iterate : Nat → List Nat → Sym → Option Out}
    (finite : L.tot = true → f.mayDiverge = false)
    (one : Runs L entry ini head startBody) (two : Runs L entry ini body iterate)
    (found : machine.fetch w = some (⟨.While head cond invs dec body hints,site,span⟩,next)) (old : σ.low c = true)
    (ok : loop p f entry site startBody cond invs dec iterate changed keeps c vers σ = some o)
    (good : Sound p L.tot o.goals) (base : Base p entry ini N ρ0 c) (start : Models p f ℓ N ρ0 σ s)
    (lands : ∀ n' ≤ n, Lands L ℓ N ρ0 n' o (.block next::k)) : L.Go n (.block w::k) s := by
  obtain ⟨ρe,agree,h⟩ := start
  simp only [loop,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true] at ok
  obtain ⟨⟨first,σ1⟩,est,⟨cur,xs,vers1⟩,sliced,ws,known,⟨ds,top⟩,begun,⟨ms,ts⟩,meas,_,⟨lowTop,lowOld⟩,a,okA,_,deep,ok⟩ := ok
  dsimp only at begun meas lowTop lowOld okA ok
  have size : ts.length = dec.length ∨ f.mayDiverge = true := by
    unfold ranking at meas
    cases div : f.mayDiverge with
    | true => exact .inr rfl
    | false => rw [div] at meas; exact .inl (measuredLength meas)
  have baseE : Base p entry ini c ρe c := base.move agree (Nat.le_refl c)
  -- the obligations of each part
  have parts : Sound p L.tot first ∧ Sound p L.tot a.goals ∧ (∀ x ∈ outer a.exits, x ∈ o.exits) ∧
      match a.next with
      | none => True
      | some h => ∃ t b gs away i vers2, operand h cond = some t ∧ stays cond = true ∧ h.low (c+xs.length+a.used) = true ∧
          iterate (c+xs.length+a.used) a.vers (h.assume (t.eq .yes)) = some b ∧ Sound p L.tot b.goals ∧
          backEdges p f entry invs dec ts changed top
            ((here false b.exits).map (fun x => (x.site,x.sym)) ++ b.next.toList.map (site,·)) = some gs ∧ Sound p L.tot gs ∧
          leaving f (c+xs.length+a.used+b.used) b.vers site h (h.assume (t.eq .no)) ((here true b.exits).map (·.sym)) =
            some (away,i,vers2) ∧ o.next = some away ∧ ∀ x ∈ outer b.exits, x ∈ o.exits := by
    cases eq : a.next with
    | none =>
      rw [eq] at ok
      simp only [Option.pure_def,Option.some.injEq] at ok
      subst ok
      exact ⟨good.left.left.left,good.right,fun _ h => h,trivial⟩
    | some h =>
      rw [eq] at ok
      simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨t,read,_,stay,_,lowH,b,okB,gs,edges,⟨away,i,vers2⟩,left,rfl⟩ := ok
      exact ⟨good.left.left.left.left.left,good.left.left.right,fun _ h => List.mem_append_left _ h,
        t,b,gs,away,i,vers2,read,stay,lowH,okB,good.left.right,edges,good.right,left,rfl,fun _ h => List.mem_append_right _ h⟩
  obtain ⟨goodFirst,goodA,outA,parts⟩ := parts
  generalize same : (⟨site,head,cond,invs,dec,body⟩ : Loop) = lp
  -- a store that reaches the top has a valuation there
  have enter : ∀ {σb ρb s'}, Holds p f ℓ ρb σb s' → Agree c ρe ρb →
      (∀ l t, σ.at l = some t → if changed.contains l then keeps l = true → (σb.at l).isSome = true else σb.at l = some t) →
      (∀ c ∈ invs, ∃ t, render p (σb.env entry) true c.prop = some t ∧ t.holds p ρb) →
      ∃ ρ', Agree c ρb ρ' ∧ Holds p f ℓ ρ' top s' ∧ Shows p ρ' (top.env entry) (σb.view p ρb ini) :=
    fun hb ag same inv => enters sliced known begun old h.facts ag baseE.past hb h.long same inv
  -- one round
  have round : ∀ n1 ≤ n, ∀ s ρt first, Agree c ρe ρt → Holds p f ℓ ρt top s →
      (∀ n2 ≤ n1, ∀ s' ρ', (L.tot = false → n2 < n1) → (L.tot = true → Less (numbers p ρ' ts) (numbers p ρt ts)) →
        Agree c ρe ρ' → Holds p f ℓ ρ' top s' → L.Go n2 (.loop lp .top false::.block next::k) s') →
      L.Go n1 (.loop lp .top first::.block next::k) s := by
    intro n1 le1 s ρt first ag ht again c0 top0
    refine L.move (fun _ _ _ _ at' => by rw [top0] at at'; cases at') (fun e bad => ?_) (fun d ran _ _ => ?_)
      (fun d v ran some => ?_)
    · simp only [effect,effectAt,top0] at bad; contradiction
    · simp only [effect,effectAt,top0,Except.ok.injEq] at ran
      subst ran
      refine ⟨_,opens top0,fun n2 c1 step at1 => ?_⟩
      have le2 : n2 ≤ n1 := step.le
      have strict : L.tot = false → n2 < n1 := fun no => by simpa [Next,no] using step
      clear step
      have up : Agree N ρ0 ρt := agree.trans (ag.less base.le)
      have baseT : Base p entry ini (c+xs.length) ρt (c+xs.length) := base.move up (by omega)
      refine one _ _ _ _ _ _ okA goodA baseT _ (by rw [← same]; exact machine.init head) n2 s
        (.loop lp .head false::.block next::k) ⟨ρt,.refl,ht⟩ (fun n3 le3 => ⟨?next,?exits⟩) c1 at1
      case exits =>
        intro x inside
        have := List.all_eq_true.mp deep x inside
        cases depth : x.depth with
        | zero => simp [depth] at this
        | succ d =>
          obtain ⟨k',out,all⟩ := (lands n3 (by omega)).exits _ (outA _ (ofOuter inside depth))
          exact ⟨k',by simpa only [unwind] using out,fun s' m => all s' (m.lift up (Nat.le_trans base.le (by omega)))⟩
      intro h' eq s' ⟨ρh,agh,hh⟩ c2 at2
      rw [eq] at parts
      obtain ⟨t,b,gs,away,i,vers2,read,stay,lowH,okB,goodB,edges,goodE,left,nextO,outB⟩ := parts
      have cnd : lp.cond = cond := by rw [← same]
      have eff : effect p f s' c2.live.stack = branch s' cond := by
        simp only [effect,effectAt,at2,cnd]; rfl
      have upH : Agree N ρ0 ρh := up.trans (agh.less (Nat.le_trans base.le (by omega)))
      have agE : Agree c ρe ρh := ag.trans (agh.less (by omega))
      refine L.move (fun _ _ _ _ at' => by rw [at2] at at'; cases at') (fun e bad real => real.1 (branchInvalid (eff ▸ bad))) (fun d ran _ _ => ?_) (fun d v ran some => ?_)
      · obtain ⟨q,rfl,val⟩ := branched hh.sim read stay (eff ▸ ran)
        refine ⟨_,tests at2,fun n4 c3 step at3 => ?_⟩
        have le4 : n4 ≤ n3 := step.le
        have gone : ∀ {n5 : Nat} {ρb : Valuation} {σb : Sym} {s''} {j : Nat}, n5 ≤ n3 →
            (h'.assume (t.eq .no)::(here true b.exits).map (·.sym))[j]? = some σb →
            Agree (c+xs.length+a.used) ρh ρb → Holds p f ℓ ρb σb s'' → Models p f ℓ N ρ0 away s'' := by
          intro n5 ρb σb s'' j _ at' agb hb
          obtain ⟨ρ',more,h''⟩ := leaves left at' hb (factsMove lowH agb hh.facts)
          exact ⟨ρ',upH.trans ((agb.trans (more.less (by omega))).less (Nat.le_trans base.le (by omega))),h''⟩
        cases q with
        | false =>
          exact (lands n4 (by omega)).next away nextO s'
            (gone (j := 0) le4 rfl .refl (hh.learn (noHolds.mpr val))) c3 at3
        | true =>
          have rounds : ∀ n5 ≤ n4, ∀ s'' x ρb, x ∈ (here false b.exits).map (fun x => (x.site,x.sym)) ++ b.next.toList.map (site,·) →
              Agree (c+xs.length+a.used) ρh ρb → Holds p f ℓ ρb x.2 s'' →
              L.Go n5 (.loop lp .top false::.block next::k) s'' := by
            intro n5 le5 s'' x ρb inside agb hb
            obtain ⟨hs,made,sub⟩ := edge edges inside
            have agB : Agree c ρe ρb := agE.trans (agb.less (by omega))
            obtain ⟨returns,inv,less⟩ := returned (ini := ini) made (fun g m => goodE g (sub g m)) finite size hb
              (baseE.past ρb agB)
            obtain ⟨ρ',agr,ht',shows⟩ := enter hb agB (fun l t at' => by
              have at'' := Option.join_eq_some_iff.mp at'
              have cutAt := cutKeeps sliced at''
              rw [Nat.zero_add] at cutAt
              have curTop : top.cur = cur := supposeCur begun
              simp only [returnsTo,Bool.and_eq_true,List.all_eq_true] at returns
              have there := returns.2
              rw [curTop] at there
              split <;> rename_i hit
              · rw [if_pos hit] at cutAt
                intro keep
                obtain ⟨u,at3⟩ := cutAt keep
                have lt := (List.getElem?_eq_some_iff.mp at3).choose
                have := there l (List.mem_range.mpr lt)
                rw [show top.at l = some u by simp [Sym.at,curTop,at3]] at this
                simp only [if_pos hit] at this
                exact this
              · rw [if_neg hit] at cutAt
                have lt := (List.getElem?_eq_some_iff.mp cutAt).choose
                have := there l (List.mem_range.mpr lt)
                rw [show top.at l = some t by simp [Sym.at,curTop,cutAt]] at this
                simp only [if_neg hit] at this
                exact beq_iff_eq.mp this) inv
            refine again n5 (by omega) s'' ρ' (fun no => by have := strict no; omega) (fun yes => ?_) (agB.trans agr) ht'
            have free := finite yes
            simp only [ranking,free,Bool.false_eq_true,if_false] at meas
            have vals := measured meas shows
            have eq : numbers p ρ' ts = dec.map fun e => (mean p (x.2.view p ρb ini) e).num := by
              have := congrArg (List.map Image.num) vals
              simpa [numbers,List.map_map,Function.comp_def] using this
            have keep : numbers p ρb ts = numbers p ρt ts := by
              refine List.map_congr_left fun u m => ?_
              have low := List.all_eq_true.mp lowOld u m
              exact congrArg Image.num (Term.sameVal low (agh.trans (agb.less (by omega)))).symm
            rw [eq,← keep]
            exact less yes
          have baseH : Base p entry ini (c+xs.length+a.used) ρh (c+xs.length+a.used) := base.move upH (by omega)
          refine two _ _ _ _ _ _ okB goodB baseH _ (by rw [← same]; exact machine.init body) n4 s'
            (.loop lp .body false::.block next::k) ⟨ρh,.refl,hh.learn (yesHolds.mpr val)⟩ (fun n5 le5 => ⟨?after,?leaves⟩) c3 at3
          case leaves =>
            intro x inside
            cases depth : x.depth with
            | succ d =>
              obtain ⟨k',out,all⟩ := (lands n5 (by omega)).exits _ (outB _ (ofOuter inside depth))
              exact ⟨k',by simpa only [unwind] using out,fun s' m => all s' (m.lift upH (Nat.le_trans base.le (by omega)))⟩
            | zero =>
              have place := ofHere inside depth
              cases leave : x.leave with
              | true =>
                rw [leave] at place
                refine ⟨_,rfl,fun s'' ⟨ρb,agb,hb⟩ => ?_⟩
                obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp (List.mem_map_of_mem (f := (·.sym)) place)
                exact (lands n5 (by omega)).next away nextO s'' (gone (j := j+1) (n5 := n5) (by omega) (by simpa using at') agb hb)
              | false =>
                rw [leave] at place
                refine ⟨_,rfl,fun s'' ⟨ρb,agb,hb⟩ => ?_⟩
                exact rounds n5 le5 s'' (x.site,x.sym) ρb
                  (List.mem_append_left _ (List.mem_map_of_mem (f := fun x : Exit => (x.site,x.sym)) place)) agb hb
          intro σb eqb s'' ⟨ρb,agb,hb⟩ c4 at4
          refine L.move (fun _ _ _ _ at' => by rw [at4] at at'; cases at') (fun e bad => ?_) (fun d ran _ _ => ?_)
            (fun d v ran some => ?_)
          · simp only [effect,effectAt,at4] at bad; contradiction
          · simp only [effect,effectAt,at4,Except.ok.injEq] at ran
            subst ran
            exact ⟨_,closes at4,fun n6 c5 step at5 => rounds n6 (by have := step.le; omega) s'' (site,σb) ρb
              (List.mem_append_right _ (List.mem_map_of_mem (by simp [eqb]))) agb hb c5 at5⟩
          · simp only [effect,effectAt,at4,Except.ok.injEq] at ran
            subst ran; contradiction
      · obtain ⟨q,rfl,_⟩ := branched hh.sim read stay (eff ▸ ran)
        contradiction
    · simp only [effect,effectAt,top0,Except.ok.injEq] at ran
      subst ran; contradiction
  -- all rounds
  have all : ∀ n1 ≤ n, ∀ s ρt first, Agree c ρe ρt → Holds p f ℓ ρt top s →
      L.Go n1 (.loop lp .top first::.block next::k) s := by
    cases tot : L.tot with
    | false =>
      intro n1
      induction n1 using Nat.strongRecOn with
      | ind n1 ih =>
        intro le s ρt first ag ht
        exact round n1 le s ρt first ag ht fun n2 _ s' ρ' lt _ ag' ht' => ih n2 (lt tot) (by omega) s' ρ' false ag' ht'
    | true =>
      intro n1 le s ρt first ag ht
      generalize eq : numbers p ρt ts = ms
      have acc := ends' _ ms rfl
      induction acc generalizing n1 s ρt first with
      | intro ms _ ih =>
        subst eq
        exact round n1 le s ρt first ag ht fun n2 _ s' ρ' _ less ag' ht' =>
          ih _ (less tot) n2 (by omega) s' ρ' false ag' ht' rfl
  obtain ⟨_,_,inv⟩ := established est (by simp) goodFirst h.fine h.facts
  obtain ⟨ρt,ag,ht,_⟩ := enter h .refl (fun l t at' => by split <;> simp [at']) inv
  refine instruct found (by simp) (fun e bad => by simp [Calls.inside,Full.perform] at bad) (fun d ran _ _ => ?_) (fun d v ran some => ?_)
  · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
    subst ran
    refine ⟨_,rfl,fun n' le => ?_⟩
    rw [same]
    exact all n' le s ρt true ag ht
  · simp only [Calls.inside,Full.perform,Except.ok.injEq] at ran
    subst ran; contradiction

#print axioms loopsBy
end Makoto.S1.Raw.Full.Goal.Erased
