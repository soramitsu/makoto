import HostHeapSharedEffects

/-! Compute all three control steps from their original program
    counters. Bound failures are distinguished from invalid calls. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Route}
    {b : Budget} {o : Heap.Oracle} {x : Full.Value}
    {fid n id : Nat} {ids : List Nat}

def atPC (fid : Nat) (r : Route) (k : Nat) : Config Window :=
  ⟨⟨fid,[.block ⟨r.code,k⟩],false,false⟩,[],k⟩

def answer (fid : Nat) (r : Route) (o : Heap.Oracle) (x : Full.Value)
    (n id : Nat) (ids : List Nat) : Answer Window State Full.Value :=
  let t := stop o x n id ids
  ⟨atPC fid r 3,t,Full.unit,[{},{},{}],[pending o x n id ids,t,t]⟩

theorem step0 (ok : select p f a = some r) (time : 0 < b.steps) :
    step machine p b {} (atPC fid r 0) = ⟨.next,.running,atPC fid r 1⟩ := by
  obtain ⟨g,fn,op⟩ := (selection ok).2.2.1
  have found : machine.fetch ⟨r.code,0⟩ =
      some (⟨request r.callee,r.make.1,r.make.2⟩,⟨r.code,1⟩) := rfl
  rw [Static.fetched' (k := []) rfl found time rfl]
  simp only [plan,request,invoke,fn,Calls.opBody op,Bool.false_eq_true,if_false]
  rfl

theorem step1 (time : 1 < b.steps) :
    step machine p b {} (atPC fid r 1) = ⟨.next,.running,atPC fid r 2⟩ := by
  have found : machine.fetch ⟨r.code,1⟩ =
      some (⟨dispose,r.release.1,r.release.2⟩,⟨r.code,2⟩) := rfl
  rw [Static.fetched' (k := []) rfl found time rfl]
  rfl

theorem step2 (time : 2 < b.steps) :
    step machine p b {} (atPC fid r 2) = ⟨.ret,.returned,atPC fid r 3⟩ := by
  have found : machine.fetch ⟨r.code,2⟩ =
      some (⟨.Return none,r.leave.1,r.leave.2⟩,⟨r.code,3⟩) := rfl
  rw [Static.fetched' (k := []) rfl found time rfl]
  rfl

theorem correct (ok : select p f a = some r) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) (initial : Good (start x n (id::ids))) (time : 3 ≤ b.steps) :
    Full.Correct machine (engine a o) p f b (atPC fid r 0) (start x n (id::ids))
      (answer fid r o x n id ids) := by
  obtain ⟨first,second,last⟩ := ownership (o := o) ok fit live initial
  have ev0 := step0 (fid := fid) (b := b) ok (by omega)
  have ev1 := step1 (fid := fid) (r := r) (b := b) (p := p) (by omega)
  have ev2 := step2 (fid := fid) (r := r) (b := b) (p := p) (by omega)
  refine ⟨?_,?_,rfl,last,[pending o x n id ids,stop o x n id ids],rfl,?_⟩
  · simp only [answer,permitted,ev0,ev1,ev2,continuing]
    exact ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _),fun _ =>
      ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _),fun _ =>
       ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _),by simp⟩⟩⟩
  · simp [answer,run,ev0,ev1,ev2,continuing]
  · intro u h
    rcases List.mem_cons.mp h with rfl|h
    · exact first
    · rw [List.mem_singleton.mp h]
      exact second

def matchesRun (b : Budget) (fuel : Nat) (out : Answer Window State Full.Value) (run : Result) : Prop :=
  (3 ≤ b.steps ∧ 3 ≤ fuel ∧ run = .success out) ∨
  ((b.steps < 3 ∨ fuel < 3) ∧ ∃ site ticks, run = .rejected .limit site ticks)

theorem execution (ok : select p f a = some r) (fit : fits p false 64 a.ty x = true)
    (live : x.live = true) (initial : Good (start x n (id::ids))) (fuel : Nat) :
    matchesRun b fuel (answer fid r o x n id ids)
      (drive machine (engine a o) p f b fuel (atPC fid r 0) (start x n (id::ids))) := by
  obtain ⟨first,second,last⟩ := ownership (o := o) ok fit live initial
  have take : effectAt machine (engine a o) p f (start x n (id::ids)) (atPC fid r 0).live.stack =
      .ok {data := pending o x n id ids} := by
    change perform a o p f _ (request r.callee) = _
    simp only [perform,request]
    rw [show effect p f a o _ (.Call (some 1) (.Fn r.callee) [.Value (.Move 0)] []) =
      some (pending o x n id ids) from make ok fit live]
  have pay : effectAt machine (engine a o) p f (pending o x n id ids) (atPC fid r 1).live.stack =
      .ok {data := stop o x n id ids} := by
    change perform a o p f _ dispose = _
    simp only [perform,dispose]
    rw [show effect p f a o _ (.Drop ⟨1,[]⟩) = some (stop o x n id ids) from release (selection ok).1]
  have done : effectAt machine (engine a o) p f (stop o x n id ids) (atPC fid r 2).live.stack =
      .ok {data := stop o x n id ids,result := some Full.unit} := rfl
  have cost0 : spent machine b (atPC fid r 0) = decide (b.steps ≤ 0) := rfl
  have cost1 : spent machine b (atPC fid r 1) = decide (b.steps ≤ 1) := rfl
  have cost2 : spent machine b (atPC fid r 2) = decide (b.steps ≤ 2) := rfl
  cases fuel with
  | zero => exact .inr ⟨.inr (by decide),_,_,rfl⟩
  | succ n0 =>
    rw [drive,cost0]
    split
    · rename_i short
      exact .inr ⟨.inl (Nat.lt_of_le_of_lt (of_decide_eq_true short) (by decide)),_,_,rfl⟩
    rename_i time0
    have left := Nat.lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr time0))
    simp only [take,first.1,if_true,step0 ok left]
    cases n0 with
    | zero => exact .inr ⟨.inr (by decide),_,_,rfl⟩
    | succ n1 =>
      rw [drive,cost1]
      split
      · rename_i short
        exact .inr ⟨.inl (Nat.lt_of_le_of_lt (of_decide_eq_true short) (by decide)),_,_,rfl⟩
      rename_i time1
      have left' := Nat.lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr time1))
      simp only [pay,second.1,if_true,step1 left']
      cases n1 with
      | zero => exact .inr ⟨.inr (by decide),_,_,rfl⟩
      | succ n2 =>
        rw [drive,cost2]
        split
        · rename_i short
          exact .inr ⟨.inl (Nat.lt_of_le_of_lt (of_decide_eq_true short) (by decide)),_,_,rfl⟩
        rename_i time2
        have left'' := Nat.lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr time2))
        simp only [done,second.1,if_true,step2 left'',last.2.1]
        exact .inl ⟨left'',by omega,rfl⟩

#print axioms correct
#print axioms execution

end Makoto.S1.HostReserve.Shared
