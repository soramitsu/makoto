import HostCellFiniteResults
import HostCellFiniteTrace

/-! Reuse the exact advice from the running path after a worker
    grant. The load takes the old word from the scheduled pool.
    Extend the allowance once at entry for the successful branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Detach (childId)
variable {p : Schema.Program} {f : Func} {sites : List Nat} {q z g a u : Start}
    {c v : Post.Config} {j : Post.Task} {o : Heap.Oracle}

theorem post (trace : Post.Trace p budget j sites c v) :
    Raw.run Raw.machine p budget c (sites.map (Post.advice j)) = (.running,v) := by
  induction trace with
  | done => rfl
  | step _ _ running _ ih => simp only [List.map_cons,Raw.run,running,Raw.continuing,if_true,ih]

theorem ordinary {lim : Raw.Budget} (path : RouteAt lim p f o sites q z) :
    ∃ xs, xs.length = sites.length ∧ Raw.run Raw.machine p lim q.ctrl xs = (.running,z.ctrl) := by
  induction path with
  | endAt => exact ⟨[],rfl,rfl⟩
  | @step i ns q t d _ _ _ go _ _ _ ih =>
    obtain ⟨ys,len,run⟩ := ih
    refine ⟨d.advice :: ys,congrArg Nat.succ len,?_⟩
    simpa only [Raw.run,go.2.2.1,Raw.continuing,if_true] using run

theorem afterGrant {s : Chain} {child : Start} {x : Int}
    (cert : Detach.Checked p f s z child g) (cut : Detach.Cutoff p f g x a u) :
    ∃ xs, xs.length = 27 + (Detach.tailSites a).length ∧
      Raw.run Raw.machine p budget z.ctrl xs = (.running,u.ctrl) := by
  obtain ⟨stop,t,r,used,pend,_⟩ := cert.steps
  obtain ⟨test,n,closed⟩ := ordinary (pend.close.route grant)
  obtain ⟨wait,k,loaded⟩ := ordinary (pend.ran grant)
  obtain ⟨cmp,m,compared⟩ := ordinary (cut.first grant)
  obtain ⟨tail,l,last⟩ := ordinary (cut.pop grant)
  have load : Raw.run Raw.machine p budget g.ctrl [({} : Raw.Advice)] =
      (.running,(Detach.resume p g x).ctrl) := by
    simp only [Raw.run,pend.go,Raw.continuing,if_true]
    rfl
  refine ⟨([55,56,0].map (Post.advice childId)) ++
    (([59,60,0,0,32].map (Post.advice childId)) ++
    (test ++ (wait ++ ([({} : Raw.Advice)] ++ (cmp ++ tail))))),?_,?_⟩
  · simp [n,k,m,l,Detach.test,Detach.waitSites,Detach.compareSites]
    omega
  · rw [Raw.splice,post used.before]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,post used.release]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,closed]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,loaded]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,load]
    simp only [Raw.continuing,if_true]
    rw [Raw.splice,compared]
    exact last

#print axioms post
#print axioms ordinary
#print axioms afterGrant
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
