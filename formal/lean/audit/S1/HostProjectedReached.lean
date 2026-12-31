import HostProjectedDrive

/-! A reached compiled reservation always advances by one tick
    when fuel and time remain. The supply of fresh names follows
    from the earlier prefix, without an extra allocation premise. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open HostBox
variable {obs : Machine.Obs} {a : Request obs} {r : Plan} {m z : HostBox.Memory obs}
    {root : Func} {n site : Nat} {loc : Schema.Span} {startAt c : Config Window}
    {w next : Window} {rest : Spine Window}

theorem Rule.nextOp (rule : Rule p f st k r u) (site : Nat) (loc : Schema.Span) :
    Raw.plan p {} ⟨k,site,loc⟩ = .next := by
  obtain ⟨g,fn,sig⟩ := rule.record
  simp [rule.syntaxAt,Plan.call,Raw.plan,Raw.invoke,fn,(bodyless sig).2.1]

theorem leavesHost (projected : extra k = true) (marked : HostReserve.marked p k = true)
    (ok : perform a.oracle p m k = .ok {data := z}) :
    z.host = {m.host with calls := Machine.put m.host.calls z.host.calls.live.store} := by
  simp only [perform,projected,marked,Bool.and_self,if_true] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rfl

theorem reached
    (path : Live Raw.machine (engine obs a.oracle) p root a.budget n
      startAt (start a root s) c m)
    (fuel : n < a.fuel) (time : c.ticks < a.budget.steps)
    (top : c.live.stack = .block w :: rest)
    (found : Raw.machine.fetch w = some (⟨k,site,loc⟩,next))
    (ok : compile p f st k = some (r,u)) (projected : extra k = true)
    (closed : Static.Closed p f) (live : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls)
    (names : m.host.calls.live.store.every StaticVec.label = true) :
    ∃ x id ids z, m.stock = id::ids ∧ Ready p m.host.calls.live.store r x ∧
      Outcome p f u m r x (choose (x.site r) (a.oracle m.next)) a.oracle id z ∧
      z.host = {m.host with calls := Machine.put m.host.calls z.host.calls.live.store} ∧
      Go Raw.machine (engine obs a.oracle) p root a.budget c m {data := z} ∧
      (Calls.Synced a.budget c m.host.calls →
        Calls.Synced a.budget (Stack.resume c next rest 1) z.host.calls) ∧
      ∀ left, drive Raw.machine (engine obs a.oracle) p root a.budget (left+1) c m =
        (drive Raw.machine (engine obs a.oracle) p root a.budget left
          (Stack.resume c next rest 1) z).before {data := z} := by
  have used := budget path
  simp only [HostBox.start,HostBox.initial,List.length_range'] at used
  have supply : 0 < m.stock.length := by omega
  obtain ⟨id,ids,stock⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos supply)
  obtain ⟨x,_,ready,z,ran,post⟩ := progress ok projected closed live names stock a.oracle
  have host := leavesHost (a := a) projected (checked ok).marked.1 ran
  have event : Raw.step machine p a.budget {} c =
      ⟨.next,.running,Stack.resume c next rest 1⟩ := by
    rw [Static.fetched' top found time rfl,(checked ok).nextOp]
    rfl
  have effect : effectAt machine (engine obs a.oracle) p root m c.live.stack =
      .ok {data := z} := by rw [top,effectAt,found]; exact ran
  have shape : (engine obs a.oracle).shape p root z = true := post.frame.shape
  refine ⟨x,id,ids,z,stock,ready,post,host,⟨effect,shape,?_,rfl⟩,?_,?_⟩
  · exact congrArg (·.status) event
  · intro synced
    rw [host]
    exact ⟨synced.1,synced.2.1,synced.2.2.1,synced.2.2.2⟩
  intro left
  have unpaid : spent machine a.budget c = false := by
    simp [spent,top,found,Nat.not_le.mpr time]
  rw [drive]
  simp only [unpaid,Bool.false_eq_true,if_false,effect,shape,if_true,event]

#print axioms Rule.nextOp
#print axioms leavesHost
#print axioms reached
end Makoto.S1.HostReserve.Projected
