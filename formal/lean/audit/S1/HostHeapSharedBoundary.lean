import HostHeapSharedPackage

/-! The ordinary engine has no table of shared owners. A reached
    SharedTryNew is therefore an invalid instruction there, even for a
    fully typed and terminating wrapper admitted by the extension. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open HostLive

variable {p : Schema.Program} {g f : Func} {i fid : Nat} {a : Interface} {r : Route}
    {obs : HostBox.Obs} {q : HostBox.Request obs} {args : List Full.Value}

private theorem serve (s : Calls.State) (dst : Option Nat) (ys : List Arg) (xs : List Spec) :
    Calls.serve p s .SharedTryNew g dst i ys xs = .error .invalid := by
  have missing (vs : List Full.Value) : Calls.operate .SharedTryNew vs = none := by
    simp [Calls.operate]
  simp only [Calls.serve,missing,require,must,bind,Except.bind]
  cases ready : (Calls.framed g && xs.isEmpty) <;> simp only [Bool.false_eq_true,if_false,if_true]
  cases arg : Calls.lend p (Calls.elems p g) s.live.store 0 g.params ys with
  | none => rfl
  | some vals =>
    obtain ⟨vs,looks,back,t⟩ := vals
    simp only
    cases st : Calls.steady (Calls.elems p g) t vs looks <;> rfl

theorem ordinary (idx : p.fns[i]? = some g) (op : Calls.opOf g = some .SharedTryNew)
    (s : HostBox.Memory obs) (o : Heap.Oracle) (dst : Option Nat) (ys : List Arg) (xs : List Spec) :
    HostReserve.perform o p s (.Call dst (.Fn i) ys xs) = .error .invalid := by
  have tag : g.intrinsic = some (.Heap .SharedTryNew) := by
    unfold Calls.opOf at op
    split at op <;> try contradiction
    cases op
    assumption
  have bad : Calls.reach p s.host.calls dst i ys xs = .error .invalid := by
    simp only [Calls.reach,idx,must,bind,Except.bind,op,serve]
  have failed : Calls.perform p s.host.calls (.Call dst (.Fn i) ys xs) = .error .invalid := by
    simp only [Calls.perform,bad,require,must,bind,Except.bind]
    cases p.fns[s.host.calls.live.fid]? <;> cases ((Calls.touched (.Call dst (.Fn i) ys xs)).all fun l =>
      !s.host.calls.live.views.contains l) <;> rfl
  simp only [HostReserve.perform,HostReserve.marked,HostBox.perform,HostBox.marked,
    Machine.perform,Machine.marked,idx,Option.bind_some,tag,Bool.false_eq_true,if_false,
    failed,Machine.ordinary,HostBox.ordinary]

theorem invalid (idx : p.fns[q.fid]? = some f) (ok : select p f a = some r)
    (depth : 0 < q.budget.depth) (steps : 0 < q.budget.steps) (fuel : 0 < q.fuel) :
    ∃ site ticks, HostReserve.enter p q = .rejected .invalid site ticks := by
  obtain ⟨_,body,⟨g,callee,op⟩,_⟩ := selection ok
  have first : Raw.beginAt machine p q.fid = some (atPC q.fid r 0) := by
    simp only [Raw.beginAt,idx,body,Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [HostReserve.enter,idx,first,Nat.ne_of_gt depth,if_false]
  cases prep : Calls.prepare p f q.args with
  | none => exact ⟨_,_,rfl⟩
  | some store =>
    have unpaid : spent machine q.budget (atPC q.fid r 0) = false := by
      change decide (q.budget.steps ≤ 0) = false
      exact decide_eq_false (Nat.not_le.mpr steps)
    have bad : effectAt machine (HostReserve.engine obs q.oracle) p f (HostBox.start q f store)
        (atPC q.fid r 0).live.stack = .error .invalid :=
      ordinary callee op _ _ (some 1) [.Value (.Move 0)] []
    cases time : q.fuel with
    | zero => omega
    | succ n =>
      simp only [drive,unpaid,Bool.false_eq_true,if_false,bad]
      exact ⟨_,_,rfl⟩

theorem boundary [Raw.Full.Goal.Meaning] (idx : p.fns[fid]? = some f)
    (ok : select p f a = some r) (good : Static.Admissible p f args)
    (pre : Raw.Full.Goal.Requires p f args) (next : Nat) :
    ¬ VC.Package.Correct p next ∧ ¬ VC.Package.AllGoals p next := by
  have no : ¬ VC.Package.Correct p next := by
    intro all
    let observe : HostBox.Obs := fun _ _ => []
    let world := Effects.World.finite []
    let req : HostBox.Request observe :=
      ⟨fid,args,⟨1,1⟩,1,fun _ => true,next,
        fun _ a => Host.fallback observe a.call a.initial,world,Calls.noInput⟩
    have safe := (all fid f r.code idx (selection ok).2.1 args good pre Calls.noInput).1
      ⟨1,1⟩ (by decide) observe world
    obtain ⟨_,_,_,_,_,_,_,runs⟩ := safe.1 1
    specialize runs req.oracle req.tape
    obtain ⟨site,ticks,bad⟩ := invalid (q := req) idx ok (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.succ_pos 0)
    dsimp only [VC.actual,VC.Bound.atFuel] at runs
    rw [bad] at runs
    exact nomatch runs.1
  exact ⟨no,fun h => no (VC.Package.equivalent.mp h)⟩

#print axioms ordinary
#print axioms invalid
#print axioms boundary

end Makoto.S1.HostReserve.Shared
