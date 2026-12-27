import EchoParentBridge
import EchoTurnRun

/-! Pair the worker granted at a fork with the entire bounded receive
    trace on exactly its socket and wake identifier. Worker budgets and
    host state are supplied at scheduling time. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Full Goal
open Worker (IOState Network Writes Accounted Scheduled Record report finalValue)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {d : Worker.Turn.Code} {fd parent : Int} {s : Store}
  {c : Cells} {m : Calls.State} {obs : Machine.Obs} {b : Budget} {fuel : Nat}

theorem Fork.handle (fork : Fork p c fd parent s) (site : Worker.Turn.Site p d)
    (active : m.live.fid = 7) (views : m.live.views = []) (room : 0 < m.room)
    (worker : Budget) (setup : 11 ≤ worker.steps) (depth : 1 < worker.depth)
    (sendDepth : 0 < b.depth) (steps : d.bound ≤ b.steps) (enough : 10 * d.bound + 4 ≤ fuel)
    (base : Meaning) (w : IOState obs) :
    FirstRead p d.fn d.body d.span c fd parent (c.worker fd parent) m w.world w.tape worker ∧
    ∃ rs last z,
      Network p fd m.input (Writes p d.sender fd base obs m.input b fuel) 1000000 w Worker.initial 0 rs z ∧
      Worker.Turn.Route p d m fd parent base b fuel 0 (EchoStart.initialized fd parent) w Worker.initial 0 rs last z ∧
      Worker.Turn.Finish p d m fd parent last z ∧
      Accounted Worker.initial 0 1000000 rs ∧ Scheduled p rs ∧
      (rs.flatMap Record.acknowledged).length ≤ (rs.flatMap Record.received).length ∧
      ∀ cell (callback : Budget) time, 2 ≤ callback.depth → 26 ≤ callback.steps → 26 ≤ time →
        EchoLock.replay p callback time (EchoLock.stats 0 0) (rs.map (report cell)) =
          .ok (finalValue rs) :=
  ⟨fork.start site.bridge.worker m active views w.world obs w.tape worker setup depth,
    (site.run active views room fork.signed parent sendDepth steps enough base w).2⟩

theorem handled {bs : List UInt8} (ok : combined bs = true) (check : Worker.Turn.verify bs = true) :
    ∃ p f a setup z d, (∀ q, Represents bs q ↔ q = p) ∧ Site p f a setup z ∧ Worker.Turn.Site p d ∧
      (∃ base, Follows p base) ∧
      ∀ base, Follows p base → ∀ b : Budget, 2 ≤ b.depth →
        ∀ input w obs (rs : Machine.Tape obs) sch o n cells,
          Served p f d.fn d.body d.span cells (active f b input) a setup z w rs base sch o n := by
  obtain ⟨p,f,a,setup,z,same,svc,site,model,execute⟩ := certified ok
  obtain ⟨q,unique,d,turn⟩ := Worker.Turn.certified (Bool.and_eq_true_iff.mp ok).2 check
  have eq := (same q).mp ((unique q).mpr rfl)
  subst q
  have transfer : EchoTransfer.check p = true :=
    (Bool.and_eq_true_iff.mp svc.boundaries.questions.program.parent).2
  exact ⟨p,f,a,setup,z,d,same,site,turn,model,
    fun base eqs budget depth input w _ rs sch o n cells =>
      (execute base eqs budget depth input w _ rs sch o n cells.mu cells.atom).serve transfer turn.bridge.worker⟩

#print axioms Fork.handle
#print axioms handled
end Makoto.S1.HostLive.StaticFlow.EchoParent
