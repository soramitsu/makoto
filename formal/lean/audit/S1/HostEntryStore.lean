import HostIntegerEntry

/-! A successful entry returns to the original function with a typed
    live store. Use this when interpreting a mutable argument's final
    value in its source postcondition. -/
namespace Makoto.S1.HostLive.StaticFlow.IntegerEntry
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {i : Nat} {f : Func} {obs : Machine.Obs}
  {n : Nat} {b : Raw.Budget} {input : Calls.Oracle} {w : Effects.World}
  {args : List Full.Value} {post next : Contract} {limit : Bool}

theorem strengthen (idx : p.fns[i]? = some f)
    (sat : Machine.VC.satisfies p i args input obs w b n limit post)
    (step : ∀ c m u v, post p f c m u v → Static.Has p false f.ret v →
      Full.typed p f m.live.store = true → next p f c m u v) :
    Machine.VC.satisfies p i args input obs w b n limit next := by
  obtain ⟨depth,g,z,store,found,start,prep,runs⟩ := sat
  rw [idx] at found
  cases found
  refine ⟨depth,f,z,store,idx,start,prep,fun rs => ?_⟩
  specialize runs rs
  dsimp only at runs ⊢
  split at runs
  · exact runs
  · rename_i out ran
    obtain ⟨same,finish⟩ := rootPreserved ran
    change root out.memory.calls = some i at same
    have alone : out.memory.calls.saved = [] :=
      List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
    simp only [root,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
      List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
      Option.some.injEq] at same
    have fn : p.fns[out.memory.calls.live.fid]? = some f := by rw [same,idx]
    have shaped : Calls.shape p out.memory.calls = true := runs.1.2.2.2.1.1
    refine ⟨runs.1,step _ _ _ _ runs.2 (returned idx ran) ?_⟩
    have live := List.all_eq_true.mp shaped out.memory.calls.live (by simp [Calls.State.acts])
    simpa only [fn] using live

theorem lengths {slots : List Nat} (selected : selection p slots = true)
    (idx : p.fns[i]? = some f) (inside : i ∈ slots)
    (typed : Static.Admissible p f args)
    (sat : Machine.VC.satisfies p i args input obs w b n limit post) :
    Machine.VC.satisfies p i args input obs w b n limit
      (fun q g c m u v => post q g c m u v ∧ Origin.lengths ⟨g,args⟩ q m) := by
  obtain ⟨depth,g,z,store,found,start,prep,runs⟩ := sat
  rw [idx] at found
  cases found
  obtain ⟨h,slot,good⟩ := member selected inside
  rw [idx] at slot
  cases slot
  obtain ⟨s,code,body,initial,ready⟩ := selectedEntry (closedCalls selected) good idx args typed b depth input
  rw [prep] at initial
  cases initial
  simp only [beginAt,idx,body,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at start
  subst z
  refine ⟨depth,f,⟨Raw.start machine i code,[],0⟩,store,idx,by simp [beginAt,idx,body],prep,fun rs => ?_⟩
  specialize runs rs
  dsimp only at runs ⊢
  split at runs
  · exact runs
  · rename_i out ran
    rcases (ready obs w rs n).2 with ⟨ans,pass,_,lens⟩ | ⟨_,_,_,bad,_⟩
    · rw [ran] at pass
      cases pass
      exact ⟨runs.1,runs.2,lens⟩
    · rw [ran] at bad
      contradiction

#print axioms strengthen
#print axioms lengths
end Makoto.S1.HostLive.StaticFlow.IntegerEntry
