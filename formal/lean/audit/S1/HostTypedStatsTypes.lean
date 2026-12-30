import HostTypedMeaningLoans
import HostTypedStatsEntry
import EchoRecordRule
import StatsConstructorBridge

/-! Recover the return type from the original function at the bottom
    of the call stack. The typed counter pair is only the first part
    of its refinement. Its declared predicate must also hold. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
open Schema HostLive EchoLock
open Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {a : HostBox.Request obs}
    {out : Answer Raw.Window (HostBox.Memory obs) Value} {m : Meaning}

open HostLive.StaticFlow.ReturnSlots

theorem returnedType (idx : p.fns[a.fid]? = some f) (run : HostReserve.enter p a = .success out) :
    Static.Has p false f.ret out.value := by
  unfold HostReserve.enter at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i g cfg atFn _
  cases Option.some.inj (atFn.symm.trans idx)
  split at run <;> try contradiction
  obtain ⟨same,finish⟩ := Reserved.preserved run
  change slots out.memory.host.calls = some (a.fid,Calls.viewsOf f,Calls.loansOf f) at same
  have alone : out.memory.host.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq] at same
  have fn : p.fns[out.memory.host.calls.live.fid]? = some f := by rw [same.1,idx]
  simp only [Calls.finish,fn,Bool.and_eq_true] at finish
  exact Static.fitsHas finish.2.1

def initialized (p : Schema.Program) (f : Func) : Bool :=
  (StatsConstructor.plan p f).any fun plan =>
    decide (plan.refined = 2 ∧ plan.second ≤ plan.first ∧ plan.first = plan.expectedFirst ∧
      plan.second = plan.expectedSecond)

theorem emptyStats (ok : initialized p f = true)
    (idx : p.fns[a.fid]? = some f) (run : HostReserve.enter p a = .success out)
    (post : @Promises m p f a.args out.memory.host.calls.live.store out.value) :
    StatsRefinement.Valid p 2 out.value ∧
      ∀ c ∈ f.ensures, StatsConstructor.satisfied out.value c = some true := by
  letI : Meaning := m
  simp only [initialized,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨plan,found,id,correct⟩ := ok
  have ck := StatsConstructor.checked found
  have good := (StatsConstructor.validity_iff (c := plan) ck.recognized ck.left ck.right).mpr correct
  rw [← id]
  exact StatsConstructor.exactPromise found good (returnedType idx run) post

theorem recorded (ok : Record.accept p f = true)
    (idx : p.fns[a.fid]? = some f) (good : Static.Admissible p f a.args)
    (run : HostReserve.enter p a = .success out)
    (post : @Promises m p f a.args out.memory.host.calls.live.store out.value) :
    StatsRefinement.Valid p 2 (Goal.slot out.memory.host.calls.live.store 0) := by
  letI : Meaning := m
  obtain ⟨shape,decl,_⟩ := Record.check ok
  obtain ⟨r,s,x,y,args,_⟩ := Record.argumentsOf shape decl (Goal.suits good)
  obtain ⟨d,u,z,tail,loc,ty,_⟩ := (Counter.parts decl).slots
  have loan : 0 ∈ Calls.mutsOf f := by rw [Calls.mutsOf,shape.params]; exact List.mem_cons_self
  have typed := Reserved.returned idx run loan (decl := d) (by rw [loc]; rfl)
  rw [ty] at typed
  obtain ⟨i,j,pair,hr,hs⟩ := (StatsRefinement.typed_iff shape.stats).mp typed
  rw [args] at post
  have le := ((Counter.promises decl pair).mp post).2.1
  rw [pair]
  exact (StatsRefinement.pair_iff shape.stats).mpr ⟨hr,hs,le⟩

#print axioms returnedType
#print axioms emptyStats
#print axioms recorded
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Refinements
