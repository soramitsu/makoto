import HostHeapAcyclicInputs
import HostHeapAcrossPackage

/-! Carry the caller's postcondition through a return from an arbitrary
    reached block. Recover the external mutable loans from the actual
    result of the ordinary return rule. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func}
    {obs : Obs} {req : HostBox.Request obs} {u : Static.St}

def Clauses (p : Schema.Program) (f : Func) (args : List Full.Value) :=
  ∀ m v, Static.Has p false f.ret v → StaticFlow.Origin.lengths ⟨f,args⟩ p m →
    (∀ k ∈ Calls.mutsOf f, Calls.intact p f m.live.store k = true) →
      Raw.Full.Goal.Promises p f args m.live.store v

theorem contracts {args : List Full.Value} (good : Static.Admissible p f args)
    (ok : f.ensures.all (Across.sameLength f) = true) : Clauses p f args :=
  fun _ _ _ lengths intact => Across.loanPost good lengths intact ok

theorem finish {t : Memory obs} {tick : Nat} {arg : Option Schema.Operand}
    {site : Nat} {loc : Span} {x : Window} {k : Spine Window} {rest : Block}
    (claims : Clauses p f req.args)
    (ready : Ready (job p f req) u t)
    (leave : Across.exit p f u (.Return arg) = true)
    (atEnd : machine.rest x = [⟨.Return arg,site,loc⟩] ++ rest)
    (room : tick < req.budget.steps) (fuel : Nat) :
    ∃ ans, drive machine (HostReserve.engine obs req.oracle) p f req.budget (fuel+1)
      ((job p f req).cfg tick (.block x::k)) t = .success ans ∧
      Raw.Full.Goal.Promises p f req.args ans.memory.host.calls.live.store ans.value := by
  simp only [Across.exit,Bool.and_eq_true,Option.isSome_iff_exists] at leave
  obtain ⟨quiet,_,act⟩ := leave
  have alone : t.host.calls.saved = [] := List.length_eq_zero_iff.mp ready.aligned.1.symm
  obtain ⟨out,v,ret,shape,final,lengths⟩ := StaticFlow.declaredReturn (m := t.host.calls)
    (root := ⟨f,req.args⟩) rfl ready.sized ready.declared ready.frame ready.active alone
      quiet act t.host.world t.host.tape
  simp only [job] at ret final
  let result := put t 0 t.stock out
  have returns : HostReserve.perform req.oracle p t (.Return arg) =
      .ok {data := result,result := some v} := by
    change HostBox.ordinary _ (Machine.perform p
      ⟨t.host.calls,t.host.world,t.host.tape⟩ (.Return arg)) = _
    rw [ret]
    rfl
  have value : Static.Has p false f.ret v := by
    have fn : p.fns[t.host.calls.live.fid]? = some f := ready.active.fn
    simp only [Calls.finish,Machine.put,fn,Bool.and_eq_true] at final
    exact Static.fitsHas final.2.1
  have intact (i : Nat) (lent : i ∈ Calls.mutsOf f) : Calls.intact p f out i = true := by
    have back : t.host.calls.live.back.map (·.1) = Calls.mutsOf f := ready.active.back
    have fn : p.fns[t.host.calls.live.fid]? = some f := ready.active.fn
    rw [← back] at lent
    obtain ⟨⟨i,q⟩,member,rfl⟩ := List.mem_map.mp lent
    simp only [Calls.finish,Machine.put,fn,Bool.and_eq_true] at final
    exact List.all_eq_true.mp final.2.2 (i,q) member
  obtain ⟨_,found,_⟩ := Series.head atEnd
  have last := lastStep (c := (job p f req).cfg tick (.block x::k)) (k := k)
    (b := req.budget) rfl found room rfl returns shape final f fuel
  exact ⟨_,last,claims _ _ value lengths intact⟩

#print axioms contracts
#print axioms finish
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
