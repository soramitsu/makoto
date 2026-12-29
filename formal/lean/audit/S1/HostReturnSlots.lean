import HostIntegerEntry

/-! For a mixed host run preserve the caller's view and exclusive
    return slots, even as stores are replaced. -/
namespace Makoto.S1.HostLive.StaticFlow.ReturnSlots
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i : Nat} {f : Func} {ret : IntTy}
  {obs : Machine.Obs} {n : Nat} {b : Raw.Budget} {c : Raw.Config Window}
  {s : Machine.Memory obs} {d : Machine.Change obs}
  {out : Full.Answer Window (Machine.Memory obs) Full.Value}

def slots (m : Calls.State) : Option (Nat × List Nat × Calls.Targets) :=
  m.bottom.map fun t => (t.1,t.2.1,t.2.2.1)

private theorem put (m : Calls.State) (t : Store) : slots (Machine.put m t) = slots m := by
  cases split : m.saved <;>
    simp only [slots,Machine.put,Calls.State.bottom,Calls.State.tags,Calls.State.acts,split,
      List.map_cons,List.map_nil,List.getLast?_cons_cons,List.getLast?_singleton,Option.map_some]
  rfl

private theorem performed {k : StmtKind} (ok : Machine.perform p s k = .ok d) :
    slots d.data.calls = slots s.calls := by
  unfold Machine.perform at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact put _ _
  · cases localStep : Calls.perform p s.calls k <;> rw [localStep] at ok <;> try contradiction
    cases ok
    exact congrArg (Option.map fun t : Calls.Tag => (t.1,t.2.1,t.2.2.1)) (Calls.keepsBottom localStep).1

private theorem branched {cond : Schema.Operand}
    (ok : Machine.ordinary s (Calls.branch s.calls cond) = .ok d) :
    slots d.data.calls = slots s.calls := by
  cases localStep : Calls.branch s.calls cond <;> rw [localStep] at ok <;> try contradiction
  simp only [Calls.branch,bindOk,reqOk,pureOk] at localStep
  obtain ⟨_,_,_,_,rfl⟩ := localStep
  cases ok
  exact put _ _

private theorem effect {stack : Raw.Spine Window}
    (ok : effectAt machine (Machine.engine obs) p f s stack = .ok d) :
    slots d.data.calls = slots s.calls := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact performed ok
    · cases ok; rfl
  · exact branched ok
  · cases ok; rfl

theorem slotsPreserved (run : drive machine (Machine.engine obs) p f b n c s = .success out) :
    slots out.memory.calls = slots s.calls ∧ Calls.finish p out.memory.calls out.value = true := by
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
    · cases rest : drive machine (Machine.engine obs) p f b n (Raw.step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at run; contradiction
      | success q =>
        rw [rest] at run
        cases run
        exact ⟨(ih rest).1.trans here,(ih rest).2⟩
    · split at run <;> try contradiction
      rename_i ends
      cases run
      exact ⟨here,ends⟩

variable {input : Calls.Oracle} {w : Effects.World} {t : Store} {tape : Machine.Tape obs}
  {post : Machine.VC.Contract} {limit : Bool}


theorem returned {j : Nat} (idx : p.fns[i]? = some f)
    (run : drive machine (Machine.engine obs) p f b n c
      ⟨Calls.boot f i t b input,w,tape⟩ = .success out)
    (exclusive : j ∈ Calls.mutsOf f) :
    out.memory.calls.saved = [] ∧ out.memory.calls.live.views = Calls.viewsOf f ∧
    out.memory.calls.live.back = Calls.loansOf f ∧
    ∃ v d, out.memory.calls.live.store.locals[j]? = some v ∧ v.live = true ∧
      f.locals[j]? = some d ∧ Static.Has p false d.ty v := by
  obtain ⟨same,finish⟩ := slotsPreserved run
  change slots out.memory.calls = some (i,Calls.viewsOf f,Calls.loansOf f) at same
  have alone : out.memory.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq] at same
  have fn : p.fns[out.memory.calls.live.fid]? = some f := by rw [same.1,idx]
  simp only [Calls.finish,fn,Bool.and_eq_true,same.2.2] at finish
  have target : (j,some ⟨j,[]⟩) ∈ Calls.loansOf f := List.mem_map.mpr ⟨j,exclusive,rfl⟩
  have ok := List.all_eq_true.mp finish.2.2 _ target
  simp only [Calls.intact,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨v,h,live,d,atSlot,fit⟩ := ok
  exact ⟨alone,same.2.1,same.2.2,v,d,h,live,atSlot,Static.fitsHas fit⟩

#print axioms returned
end Makoto.S1.HostLive.StaticFlow.ReturnSlots
