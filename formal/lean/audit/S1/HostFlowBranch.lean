import HostStaticLocal
import HostStaticFlow
import DataCallSafe

/-! Control transfer for the host engine. Branches consume no replies.
    A successful check describes the chosen arm, its joined normal
    successor and each exit that can propagate to a surrounding loop. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {allows : Nat → Bool} {p : Schema.Program} {f : Func} {st u : Static.St} {m : Calls.State}
  {o : Static.Out} {obs : Machine.Obs} {cond : Schema.Operand}

private theorem protectedViews {k : StmtKind}
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m) (quiet : Calls.gentle f k = true) :
    ((Calls.touched k).all fun l => !m.live.views.contains l) = true := by
  rw [live.shared]
  exact (Bool.and_eq_true_iff.mp quiet).1

private theorem branchFixed {s : Store} {d : Full.Change}
    (ran : Full.branch s cond = .ok d) : Calls.Fixed p f s d.data :=
  fun _ _ _ _ => Calls.insideStays (f := f) (k := .If cond [] []) (d := d) (by simp [Calls.whole]) ran

/-- At a loop test, a checked boolean operand cannot move a shared
    parameter. The view check in Calls.branch succeeds automatically. -/
theorem guardStep (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (ok : Static.operand p f st cond = some (.Bool,u))
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ out adv, (Machine.engine obs).branch ⟨m,w,rs⟩ cond =
      .ok {data := ⟨Machine.put m out,w,rs⟩,advice := adv} ∧
      adv.failed = false ∧ Calls.Fixed p f m.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m out) := by
  obtain ⟨q,t,ran,model⟩ := Static.branchOk live.model ok
  refine ⟨t,{condition := q},?_,rfl,branchFixed ran,live.put closed model (live.tickets.branch ran)⟩
  simp only [Machine.engine,Calls.branch,Calls.condStill ok,ran]
  rfl

theorem ifStep {yes no : Block} (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (quiet : Calls.gentle f (.If cond yes no) = true)
    (ok : action p f allows (.If cond yes no) st = some o)
    (w : Effects.World) (rs : Machine.Tape obs) (site : Nat) (sp : Span) :
    ∃ out adv body, Machine.perform p ⟨m,w,rs⟩ (.If cond yes no) =
      .ok {data := ⟨Machine.put m out,w,rs⟩,advice := adv} ∧
      Raw.plan p adv ⟨.If cond yes no,site,sp⟩ = .enter body ∧
      Calls.Fixed p f m.live.store out ∧
      ∃ a result, StaticSite.Frame p f (Calls.viewsOf f) a (Machine.put m out) ∧
        block p f allows body a = some result ∧
        (∀ e, result.next = some e → ∃ e', Static.Sub p f e e' ∧ o.next = some e') ∧
        (∀ x ∈ result.exits, x ∈ o.exits) := by
  simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,v,read,_,rfl,a,one,b,two,rfl⟩ := ok
  obtain ⟨q,t,ran,model⟩ := Static.branchOk live.model read
  refine ⟨t,{condition := q},if q then yes else no,?_,rfl,branchFixed ran,v,if q then a else b,?_⟩
  · simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
      live.active,protectedViews live quiet,Calls.inside,Full.perform,ran]
    rfl
  · refine ⟨live.put closed model (live.tickets.branch ran),?_,?_,?_⟩
    · cases q <;> assumption
    · intro e next
      have member : e ∈ a.next.toList ++ b.next.toList := by
        cases q with
        | false => exact List.mem_append.mpr (.inr (Option.mem_toList.mpr next))
        | true => exact List.mem_append.mpr (.inl (Option.mem_toList.mpr next))
      obtain ⟨y,eq,sub⟩ := Static.met (p := p) (f := f) member
      exact ⟨y,sub,eq⟩
    · intro x inside
      cases q with
      | false => exact List.mem_append.mpr (.inr inside)
      | true => exact List.mem_append.mpr (.inl inside)

/-- The checker computed a result for every listed arm, at exactly
    the state obtained by accepting its pattern. -/
private theorem armAt {as : List SwitchArm} {moved : Bool} {t : Schema.Ty}
    {all : List Static.Out} (ok : arms p f allows as moved t st = some all)
    (i : Nat) (y : SwitchArm) (atArm : as[i]? = some y) :
    ∃ a z, Static.arrive p f moved t st y.pattern = some a ∧
      block p f allows y.body a = some z ∧ z ∈ all := by
  induction as generalizing all i with
  | nil => simp at atArm
  | cons x xs ih =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,one,zs,rest,rfl⟩ := ok
    cases i with
    | zero =>
      simp at atArm
      subst y
      obtain ⟨pat,code⟩ := x
      simp only [arm,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
      obtain ⟨a,start,body⟩ := one
      exact ⟨a,z,start,body,by simp⟩
    | succ i =>
      obtain ⟨a,z',start,body,inside⟩ := ih rest i (by simpa using atArm)
      exact ⟨a,z',start,body,by simp [inside]⟩

theorem switchStep {scrutinee : Schema.Operand} {as : List SwitchArm} (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (quiet : Calls.gentle f (.Switch scrutinee as) = true)
    (ok : action p f allows (.Switch scrutinee as) st = some o)
    (w : Effects.World) (rs : Machine.Tape obs) (site : Nat) (sp : Span) :
    ∃ out adv body, Machine.perform p ⟨m,w,rs⟩ (.Switch scrutinee as) =
      .ok {data := ⟨Machine.put m out,w,rs⟩,advice := adv} ∧
      Raw.plan p adv ⟨.Switch scrutinee as,site,sp⟩ = .enter body ∧
      Calls.Fixed p f m.live.store out ∧
      ∃ a result, StaticSite.Frame p f (Calls.viewsOf f) a (Machine.put m out) ∧
        block p f allows body a = some result ∧
        (∀ e, result.next = some e → ∃ e', Static.Sub p f e e' ∧ o.next = some e') ∧
        (∀ x ∈ result.exits, x ∈ o.exits) := by
  simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,_,read,_,total,all,checked,rfl⟩ := ok
  obtain ⟨i,pat,a,t,ran,atPattern,start,model⟩ :=
    Static.selectOk live.model read total fun i pat atPattern => by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
      obtain ⟨y,atArm,rfl⟩ := atPattern
      obtain ⟨v,_,known,_⟩ := armAt checked i y atArm
      exact ⟨v,known⟩
  simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
  obtain ⟨y,atArm,rfl⟩ := atPattern
  obtain ⟨_,z,known,body,inside⟩ := armAt checked i y atArm
  rw [start] at known
  cases known
  have fixed : Calls.Fixed p f m.live.store t := by
    intro l d decl slice
    refine Calls.insideStays (f := f) (d := {data := t,advice := {arm := i}})
      (k := .Switch scrutinee as) ?_ ran
    intro inside
    obtain ⟨arm,member,bound⟩ := List.mem_flatMap.mp inside
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_,_,arrive,_,_⟩ := armAt checked j arm found
    rw [Calls.arrivedFlat arrive bound decl] at slice
    contradiction
  refine ⟨t,{arm := i},y.body,?_,?_,fixed,a,z,live.put closed model (live.tickets.selected ran),body,?_,?_⟩
  · simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
      live.active,protectedViews live quiet,Calls.inside,Full.perform,ran]
    rfl
  · simp [Raw.plan,atArm]
  · intro e next
    have member : e ∈ all.filterMap (·.next) := List.mem_filterMap.mpr ⟨z,inside,next⟩
    obtain ⟨v,eq,sub⟩ := Static.met (p := p) (f := f) member
    exact ⟨v,sub,eq⟩
  · intro x here
    exact List.mem_flatMap.mpr ⟨z,inside,here⟩

#print axioms guardStep
#print axioms ifStep
#print axioms switchStep
end Makoto.S1.HostLive.StaticFlow
