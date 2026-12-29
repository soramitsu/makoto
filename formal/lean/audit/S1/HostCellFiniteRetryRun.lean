import HostCellFiniteRetry

/-! The resumed poll uses task two's final table. Both visits to the
    guard share one raw trace and one step allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park.Recheck
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {s : Chain} {z child g a u v q w : Start}
    {r : Table} {last : Ending.Ctrl}

def polledAgain (p : Schema.Program) (r : Table) (v : Start) :=
  EchoCounter.after (Park.finished r) 1 10 2 3 .poll (save p v) 1

theorem readOne (worker : Park.Worker p f s g w r) (v : Start) :
    let next := polledAgain p r v
    (∀ out, Tasks.Fire (full p f) (Park.finished r) 1 10
        (.atomic 2 3 (EchoCounter.op .poll (save p v))) out ↔ out = .running next) ∧
      next.tasks.read 1 = some (.live 10 (loaded p v)) ∧
      next.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧ Again.Count next 1 := by
  intro next
  have count : Again.Count (Park.finished r) 1 := worker.incremented
  exact ⟨fun _ => EchoCounter.transition rfl count,rfl,rfl,rfl⟩

theorem execution (cert : Detach.Checked p f s z child g)
    (cut : Detach.Cutoff p f g 0 a u) (tail : Detach.tailSites a = [0])
    (tag : Park.declaration p = true) (free : hole u 48 = true)
    (path : Repeated p f u v q) (endAt : Ending.EndedAt limit p f q last) :
    ∃ c xs, Ending.ExecutionAt 138 178 p c xs last := by
  obtain ⟨c,xs,begin,len,run⟩ := Trace.toSpawn cert.spawn
  obtain ⟨ys,size,continued⟩ := Ending.afterGrant cert cut
  rw [tail] at size
  have start : Raw.run Raw.machine p budget c (xs ++ ys) = (.running,u.ctrl) := by
    rw [Raw.splice,run]
    exact continued
  obtain ⟨zs,k,reached⟩ := Ending.ordinary (path.path grant)
  obtain ⟨ws,n,compared⟩ := Ending.ordinary (path.ran grant)
  have turn : (Raw.step Raw.machine p limit {switches := true} u.ctrl).status = .switched :=
    (Park.switched cut tag free (by decide : 129 ≤ limit.steps)).1
  let post := ({switches := true} : Raw.Advice) ::
      (zs ++ (({} : Raw.Advice) :: (ws ++ Ending.ops)))
  have done : Raw.run Raw.machine p limit u.ctrl post = (.returned,last) := by
    have switch : (Raw.step Raw.machine p limit {switches := true} u.ctrl).state =
        (Park.resume p limit u).ctrl := rfl
    have load : (Raw.step Raw.machine p limit {} v.ctrl).state = (loaded p v).ctrl := rfl
    unfold post
    rw [Raw.run,turn,switch]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,reached]
    simp only [Raw.continuing,if_true]
    rw [Raw.run,path.go,load]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,compared]
    exact endAt.run
  have result : Raw.run Raw.machine p limit c ((xs ++ ys) ++ post) = (.returned,last) := by
    rw [Raw.splice,Raw.continuedRun (b := budget) (d := limit) (by decide) rfl start]
    exact done
  refine ⟨c,_,Ending.resultAt begin ?_ endAt.ticks result⟩
  simp [post,len,size,k,n,sites,Detach.compareSites,Ending.ops]

#print axioms readOne
#print axioms execution
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park.Recheck
