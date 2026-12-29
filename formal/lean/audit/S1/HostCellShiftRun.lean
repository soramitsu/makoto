import HostCellShiftClock

/-! Project the checked shift theorem to each remaining step limit.
    The retained suffix, exclusive result and control replay refer
    to the same run of function 6 on the actual argument buffer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (shiftKind usedOps usedPath)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {g : Func} {b : Raw.Budget} {up : Config}
    {xs ys : List Int} {u k : Nat} {code : Raw.Block} {stream : Calls.Oracle}

def invoke (p : Schema.Program) (b : Raw.Budget) (code : Raw.Block)
    (stream : Calls.Oracle) (xs : List Int) (u k : Nat) :=
  Calls.enter p 6 (EchoShiftInput.args xs k u) b (fuel b code) stream

structure Returned (p : Schema.Program) (b : Raw.Budget) (up : Config) (code : Raw.Block)
    (stream : Calls.Oracle) (xs ys : List Int) (u k : Nat) (out : Calls.Good) : Prop where
  execution : invoke p b code stream xs u k = .success out
  verified : Calls.Ensures p 6 (EchoShiftInput.args xs k u) b (fuel b code) out stream
  value : out.value = Raw.Full.unit
  array : out.memory.live.store.locals[0]? = some (EchoParse.input ys)
  ready : EchoBuffer.Ready ys (u-k)
  suffix : EchoBuffer.view ys (u-k) = (EchoBuffer.view xs u).drop k
  control : Raw.run Raw.machine p (budget up b) (lift up (init code)) out.choices =
    (.running,Raw.Nesting.resume up out.state.ticks)
  within : out.state.ticks ≤ b.steps

def Result (p : Schema.Program) (b : Raw.Budget) (up : Config) (code : Raw.Block)
    (stream : Calls.Oracle) (xs : List Int) (u k threshold : Nat) : Prop :=
  (b.steps < threshold ∧ Limit p b up code (invoke p b code stream xs u k)) ∨
    ∃ ys out, Returned p b up code stream xs ys u k out ∧ out.state.ticks ≤ threshold

private theorem finish {out : Calls.Good}
    (entry : Raw.beginAt Raw.machine p 6 = some (init code))
    (run : invoke p b code stream xs u k = .success out)
    (value : out.value = Raw.Full.unit)
    (array : out.memory.live.store.locals[0]? = some (EchoParse.input ys))
    (ready : EchoBuffer.Ready ys (u-k))
    (suffix : EchoBuffer.view ys (u-k) = (EchoBuffer.view xs u).drop k)
    (up : Config) : Returned p b up code stream xs ys u k out := by
  have proof := Calls.ensured run
  obtain ⟨_,_,_,⟨_,_,beginAt,_,_⟩,did⟩ := Calls.opened run
  rw [entry] at beginAt
  cases beginAt
  refine ⟨run,proof,value,array,ready,suffix,success did up,?_⟩
  obtain ⟨_,_,_,_,⟨_,_,start,_,_⟩,correct,_⟩ := proof
  rw [entry] at start
  cases start
  exact Raw.returnedBound (by exact Nat.zero_le _) correct.2.1

private theorem bounded {d : Raw.Budget} {out other : Calls.Good}
    (entry : Raw.beginAt Raw.machine p 6 = some (init code))
    (run : invoke p b code stream xs u k = .success out)
    (less : d.steps ≤ b.steps) (same : d.depth = b.depth)
    (earlier : invoke p d code stream xs u k = .success other) :
    out.state.ticks ≤ d.steps := by
  obtain ⟨f,_,s,⟨pos,slot,start,src,prepared⟩,did⟩ := Calls.opened run
  rw [entry] at start
  cases start
  have beginCall : Calls.Begins p 6 (EchoShiftInput.args xs k u) d f (init code) s :=
    ⟨by omega,slot,entry,src,prepared⟩
  have identical : Calls.boot f 6 s d stream = Calls.boot f 6 s b stream := by
    rw [Calls.boot,Calls.boot,same]
  have proof := Calls.ensured earlier
  rw [invoke,Calls.starts beginCall,identical] at earlier
  rcases PostCount.shorten less same
      (PostCount.enough (n := fuel d code) (Nat.lt_succ_self _)) did with yes|cut
  · rw [yes] at earlier
    cases earlier
    obtain ⟨_,_,_,_,⟨_,_,first,_,_⟩,correct,_⟩ := proof
    rw [entry] at first
    cases first
    exact Raw.returnedBound (by exact Nat.zero_le _) correct.2.1
  · obtain ⟨_,_,_,_,_,_,bad⟩ := cut
    rw [earlier] at bad
    contradiction

theorem allowance (shifts : EchoTyped.Shifts p) (ready : EchoBuffer.Ready xs u) (le : k ≤ u)
    (stream : Calls.Oracle) :
    ∃ g code depth steps, p.fns[6]? = some g ∧ g.body = some code ∧
      ∀ b : Raw.Budget, depth ≤ b.depth → ∀ up : Config,
        Result p b up code stream xs u k steps := by
  obtain ⟨f,code,slot,body,returns⟩ := ready.shift shifts le
  obtain ⟨depth,steps,total⟩ := returns stream
  have entry : Raw.beginAt Raw.machine p 6 = some (init code) := by
    simp [Raw.beginAt,slot,body,init]
  refine ⟨f,code,depth,steps,slot,body,fun b deep up => ?_⟩
  by_cases enough : steps ≤ b.steps
  · obtain ⟨out,ran,⟨value,ys,array,next,suffix⟩,_⟩ :=
      total b deep enough (fuel b code) (Nat.lt_succ_self _)
    let d : Raw.Budget := ⟨steps,b.depth⟩
    obtain ⟨other,small,_⟩ := total d deep (Nat.le_refl _) (fuel d code) (Nat.lt_succ_self _)
    exact .inr ⟨_,_,finish entry ran value array next suffix up,
      bounded (b := b) (d := d) (xs := xs) (u := u) (k := k) (stream := stream)
        entry ran enough rfl small⟩
  · let d : Raw.Budget := ⟨steps,b.depth⟩
    obtain ⟨out,ran,⟨value,ys,array,next,suffix⟩,_⟩ :=
      total d deep (Nat.le_refl _) (fuel d code) (Nat.lt_succ_self _)
    obtain ⟨_,_,s,⟨pos,fn,start,src,prepared⟩,did⟩ := Calls.opened ran
    rw [entry] at start
    cases start
    cases Option.some.inj (slot.symm.trans fn)
    have beginCall : Calls.Begins p 6 (EchoShiftInput.args xs k u) b f (init code) s := by
      exact ⟨pos,slot,entry,src,prepared⟩
    have less : b.steps ≤ d.steps := Nat.le_of_not_ge enough
    rcases PostCount.shorten less rfl
        (PostCount.enough (n := fuel b code) (Nat.lt_succ_self _)) did with pass|cut
    · have eq : invoke p b code stream xs u k = .success out := by
        rw [invoke,Calls.starts beginCall]
        exact pass
      have success := finish entry eq value array next suffix up
      exact .inr ⟨_,_,success,Nat.le_trans success.within less⟩
    · refine .inl ⟨Nat.lt_of_not_ge enough,?_⟩
      rw [invoke,Calls.starts beginCall]
      exact limit cut up

#print axioms allowance
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
