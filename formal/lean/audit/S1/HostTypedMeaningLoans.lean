import HostReserveRun
import HostReturnSlots

/-! A successful run of the heap-aware engine returns each exclusive
    argument in the original function's slot and with its declared type.
    The saved activation list can grow and shrink during the run. -/
namespace Makoto.S1.HostLive.StaticFlow.ReturnSlots.Reserved
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {o : HostBox.Oracle}
  {n : Nat} {b : Raw.Budget} {c : Raw.Config Window}
  {s : HostBox.Memory obs} {d : HostBox.Change obs}
  {out : Full.Answer Window (HostBox.Memory obs) Full.Value}

theorem put (m : Calls.State) (t : Store) : slots (Machine.put m t) = slots m := by
  cases h : m.saved <;>
    simp only [slots,Machine.put,Calls.State.bottom,Calls.State.tags,Calls.State.acts,h,
      List.map_cons,List.map_nil,List.getLast?_cons_cons,List.getLast?_singleton,Option.map_some]
  rfl

theorem perform {k : StmtKind} (ok : HostReserve.perform o p s k = .ok d) :
    slots d.data.host.calls = slots s.host.calls := by
  rcases HostReserve.casesOf ok with plain | ⟨site,id,ids,_,_,rfl⟩
  · unfold HostBox.perform at plain
    split at plain
    · split at plain <;> try contradiction
      cases plain
      exact put _ _
    unfold Machine.perform at plain
    split at plain
    · split at plain <;> try contradiction
      split at plain <;> try contradiction
      cases plain
      exact put _ _
    cases localStep : Calls.perform p s.host.calls k <;> rw [localStep] at plain <;> try contradiction
    cases plain
    exact congrArg (Option.map fun t : Calls.Tag => (t.1,t.2.1,t.2.2.1)) (Calls.keepsBottom localStep).1
  exact put _ _

theorem effect {stack : Raw.Spine Window}
    (ok : effectAt machine (HostReserve.engine obs o) p f s stack = .ok d) :
    slots d.data.host.calls = slots s.host.calls := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact perform ok
    · cases ok; rfl
  · rename_i _ loop _ _
    change HostBox.ordinary s (Machine.ordinary s.host (Calls.branch s.host.calls _)) = .ok d at ok
    cases localStep : Calls.branch s.host.calls loop.cond <;> rw [localStep] at ok <;> try contradiction
    simp only [Calls.branch,bindOk,reqOk,pureOk] at localStep
    obtain ⟨_,_,_,_,rfl⟩ := localStep
    cases ok
    exact put _ _
  · cases ok; rfl

theorem preserved (run : drive machine (HostReserve.engine obs o) p f b n c s = .success out) :
    slots out.memory.host.calls = slots s.host.calls ∧
      Calls.finish p out.memory.host.calls out.value = true := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at run
    dsimp only at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    rename_i d step
    have here := effect step
    split at run <;> try contradiction
    split at run <;> try contradiction
    · cases rest : drive machine (HostReserve.engine obs o) p f b n
        (Raw.step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at run; contradiction
      | success q =>
        rw [rest] at run
        cases run
        exact ⟨(ih rest).1.trans here,(ih rest).2⟩
    · split at run <;> try contradiction
      rename_i ends
      cases run
      exact ⟨here,ends⟩

theorem returned {a : HostBox.Request obs} {j : Nat} {decl : Schema.LocalDecl}
    (idx : p.fns[a.fid]? = some f) (run : HostReserve.enter p a = .success out)
    (loan : j ∈ Calls.mutsOf f) (typed : f.locals[j]? = some decl) :
    Static.Has p false decl.ty (slot out.memory.host.calls.live.store j) := by
  unfold HostReserve.enter at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i g cfg atFn _
  cases Option.some.inj (atFn.symm.trans idx)
  split at run <;> try contradiction
  obtain ⟨same,finish⟩ := preserved run
  change slots out.memory.host.calls = some (a.fid,Calls.viewsOf f,Calls.loansOf f) at same
  have alone : out.memory.host.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq] at same
  have fn : p.fns[out.memory.host.calls.live.fid]? = some f := by rw [same.1,idx]
  simp only [Calls.finish,fn,Bool.and_eq_true,same.2.2] at finish
  have target : (j,some ⟨j,[]⟩) ∈ Calls.loansOf f := List.mem_map.mpr ⟨j,loan,rfl⟩
  have ok := List.all_eq_true.mp finish.2.2 _ target
  simp only [Calls.intact,typed,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨v,h,_,_,e,fit⟩ := ok
  cases Option.some.inj e
  rw [slot,h]
  exact Static.fitsHas fit

#print axioms perform
#print axioms effect
#print axioms preserved
#print axioms returned
end Makoto.S1.HostLive.StaticFlow.ReturnSlots.Reserved
