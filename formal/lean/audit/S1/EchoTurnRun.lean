import EchoTurnRoute

/-! A worker starting with the zero buffer handles any admitted stream
    with one receive budget of a million rounds. The accounting theorem
    applies to precisely the records read by the lock callbacks. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Turn
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t mid : Store} {m : Calls.State} {obs : Machine.Obs}
    {fd parent : Int} {n u fuel : Nat} {xs : List Int} {b : Budget} {base : Meaning}
    {w z : IOState obs} {out : EchoBuffer.Result (IOState obs)}

variable {d : Code}

theorem Site.run (site : Site p d) (active : m.live.fid = 7) (views : m.live.views = [])
    (room : 0 < m.room) (signed : Data.inRange .I64 fd = true) (parent : Int)
    (depth : 0 < b.depth) (steps : d.bound ≤ b.steps) (enough : 10 * d.bound + 4 ≤ fuel)
    (base : Meaning) (w : IOState obs) :
    let s := EchoStart.initialized fd parent
    EchoReceive.Trace p (EchoStart.initOps d.body.loop)
      ⟨Machine.put m (EchoStart.entry fd parent),w.world,w.tape⟩
      ⟨Machine.put m s,w.world,w.tape⟩ ∧
    ∃ rs last z,
      Network p fd m.input (Writes p d.sender fd base obs m.input b fuel) 1000000 w initial 0 rs z ∧
      Route p d m fd parent base b fuel 0 s w initial 0 rs last z ∧
      Finish p d m fd parent last z ∧
      Accounted initial 0 1000000 rs ∧ Scheduled p rs ∧
      (rs.flatMap Record.acknowledged).length ≤ (rs.flatMap Record.received).length ∧
      ∀ cell (callback : Budget) time, 2 ≤ callback.depth → 26 ≤ callback.steps → 26 ≤ time →
        EchoLock.replay p callback time (EchoLock.stats 0 0) (rs.map (report cell)) =
          .ok (finalValue rs) := by
  obtain ⟨beginLoop,ready⟩ := site.initialized active views signed parent w
  obtain ⟨rs,z,run⟩ := network site.drain.service.boundaries.questions site.drain.guarantee
    signed depth steps enough base m.input 1000000 w Worker.empty
  obtain ⟨last,trace,done⟩ := site.follow active views room run ready rfl
  have order : Scheduled p rs := .service run
  exact ⟨beginLoop,rs,last,z,run,trace,done,run.accounted,order,
    by simpa using run.accounted.total Worker.empty,
    fun cell callback time d s t => (site.exact rs order callback time d s t cell).1⟩

#print axioms Site.run
end Makoto.S1.HostLive.StaticFlow.Worker.Turn
