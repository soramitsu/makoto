import WindowsWorkerPair
import WindowsWorkerDelivery

/-! Construct the matching registry at a cooperative worker return.
    The earlier pool and waiter must identify the same task pair.
    We check the local spawn and blocking join on that pool. We do
    not infer which raw instructions ran between observations. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
open Schema
open Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {c : Codes V} {x : System C V} {s : Links.State V} [DecidableEq V]

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair
open Raw.Full.Goal
open Raw.Full.Goal.WindowsMeaning
open NativeProof EvidenceReplay Generated

variable {bsCore : List UInt8} {tPacket : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table} {joiner : Thread Unit V} {a : Answer V} {y : Raw.Config C}

theorem windowsMatched
    (ok : Raw.Full.Goal.Carriers.Live.windows bsCore = some (p,tPacket,ids,fid,r))
    (seed : Seed) (early later rest : List (Answer V)) {pool : Pool V}
    (prior : (run cur p b c (initial cur p fid seed) early).pool = pool)
    (arrived : run cur p b c (initial cur p fid seed) (early ++ later) = x)
    (seen : x.stack x.pool.current.id = some y)
    (found : waitingFor x.pool = some joiner)
    (done : (event cur p b x.pool a y).status = .returned)
    (live : (run cur p b c x (a :: rest)).pool.stop = .live)
    (worker : x.pool.current.id = pool.next)
    (caller : joiner.status.id = pool.current.id)
    {xs : List (Lifecycle.Windows.Change V)} (past : Links.Trace Links.start xs s)
    (next : pool.next = (Numbering.decode xs).next)
    (room : s.last + 1 < 2^64) (space : (liveOthers pool).length + 1 < 4096) :
    let z := tick cur p b c x a
    let grant := spawn pool true
    let prefixTrace := Numbering.pair xs pool
    let k := s.last + 1
    let j := (Numbering.decode xs).key pool.current.id
    pool.stop = .live ∧ p.entry = some fid ∧ Generated.AllGoals p tPacket ∧
    Handed cur p b x z joiner a.value fid (early ++ later).length ∧
    grant.log = (pool.current.id,.handle (some pool.next)) :: pool.log ∧
    joinOrDetach grant pool.next true =
      {grant with current := {grant.current with wait := .join pool.next}} ∧
    1 < k ∧ k ≠ j ∧
    ∃ t, Links.Trace Links.start (prefixTrace ++ [.update k (.finish a.value) .keep]) t ∧
      Links.Valid t ∧ Links.find k t.rows = held j (some a.value) ∧
      (Delay t k j (fun u => Delivered z.pool joiner.status.id a.value ∧ Copied u k j a.value) ∨
        Follows cur p b c joiner.status.id k j a.value rest z t) := by
  have initialLive : pool.stop = .live := by
    apply Classical.byContradiction
    intro stoppedAt
    have halted := stopped cur p b c (run cur p b c (initial cur p fid seed) early)
      (later ++ a :: rest) (by rw [prior]; exact stoppedAt)
    have cut : run cur p b c (run cur p b c (initial cur p fid seed) early) later = x := by
      simpa only [run,List.foldl_append] using arrived
    simp only [run,List.foldl_append] at halted
    unfold run at cut
    rw [cut] at halted
    unfold run at live prior
    rw [halted,prior] at live
    contradiction
  obtain ⟨source,_⟩ := Raw.Full.Goal.Carriers.Live.decided.mp ok
  obtain ⟨_,checked⟩ := sourceEntry source
  have valid := (registry (cur := cur) (b := b) (c := c) checked seed early
    (by rw [prior]; exact initialLive)).1.1
  unfold Backed at valid
  rw [prior] at valid
  obtain ⟨_,_,_,owner,_,listed⟩ := head.mp valid
  have fresh (w : Thread Unit V) (mem : w ∈ pool.rest) : w.status.id < pool.next :=
    (listed.2 w mem).2.1
  have nonRoot : x.pool.current.id ≠ 1 := by
    rw [worker,next]
    exact Nat.ne_of_gt (Numbering.aligned past).base
  obtain ⟨reply,blocked,names,_,key,u,trace,row⟩ :=
    Numbering.paired (request := true) past next owner fresh room ⟨rfl,space⟩
  let m := Numbering.decode (Numbering.pair xs pool)
  have joined : Links.find (m.key x.pool.current.id) u.rows = held (m.key joiner.status.id) none :=
    by rw [worker,caller]; exact row
  have result := windowsDelivery ok seed (early ++ later) rest arrived seen nonRoot found done live
    m.key trace joined
  have childId : m.key x.pool.current.id = s.last + 1 := by rw [worker]; exact key
  have parentId : m.key joiner.status.id = (Numbering.decode xs).key pool.current.id := by
    rw [caller]; exact congrFun names _
  dsimp only at result
  rw [childId,parentId] at result
  obtain ⟨index,goals,handoff,child,other,t,finish,valid,heldRow,restored⟩ := result
  exact ⟨initialLive,index,goals,handoff,reply,blocked,child,other,t,Numbering.appendStep trace finish,
    valid,heldRow,restored⟩

#print axioms windowsMatched
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
