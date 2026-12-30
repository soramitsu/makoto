import HostWorkerSharedSearch
import HostWorkerSharedAtomicCut

/-! Locate the atomic operation without accepting any other
    instruction as a synchronization point. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

theorem foundCounter (sites : EchoClose.Bundle p g loc body.code counter)
    (room : 20 ≤ b.steps)
    (ran : run p g b 2 (closing w body x t).ctrl (after w x t) =
      some (beforeFetch w body,closed w x t)) :
    locate p b (closing w body x t) = some (.add 2) := by
  let c := EchoStart.cursor w.ctrl.saved 17 body.outside
  let e := beforeFetch w body
  have at50 : body.code[4]? = some ⟨EchoClose.close,50,loc 50⟩ := fetchedAt sites 0
  have at51 : body.code[5]? = some ⟨EchoClose.keep 33 34,51,loc 51⟩ := fetchedAt sites 1
  have at52 : body.code[6]? = some ⟨EchoClose.fetch,52,loc 52⟩ := fetchedAt sites 2
  have fuel : 2 ≤ Raw.rank b c := by
    have tick : c.ticks = 17 := rfl
    rw [Raw.rank,tick]
    omega
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le fuel
  have amount : Raw.rank b c + 1 = n+1+1+1 := by omega
  have start : Raw.Full.place Raw.machine c.live.stack = 50 := by
    simp only [Raw.Full.place,c,EchoStart.cursor,EchoStart.Body.outside,
      Raw.machine,Raw.advance,at50];rfl
  rw [locate,sites.worker]
  change find p g b (Raw.rank b c+1) 0 c (after w x t) = _
  rw [amount]
  change run p g b 2 c (after w x t) = some (e,closed w x t) at ran
  apply nextSearch ran rfl (.inl start)
  intro a v _ step
  change run p g b 1 (Raw.step Raw.machine p b a c).state v = some (e,_) at step
  have next := firstClose (w := w) (a := a) (b := b) sites (by omega)
  change (Raw.step Raw.machine p b a c).state = _ at next
  rw [next] at step ⊢
  have copy : Raw.Full.place Raw.machine [.block ⟨body.code,5⟩] = 51 := by
    simp only [Raw.Full.place,Raw.machine,Raw.advance,at51];rfl
  apply nextSearch step rfl (.inr copy)
  intro d s _ last
  rw [run] at last
  split at last <;> try contradiction
  obtain ⟨same,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  rw [same]
  have free : spent Raw.machine b e = false := by
    simp [spent,e,beforeFetch,EchoStart.cursor,Nat.not_le_of_lt (by omega : 19 < b.steps)]
  have pc : Raw.Full.place Raw.machine e.live.stack = 52 := by
    simp only [Raw.Full.place,e,beforeFetch,EchoStart.cursor,Raw.machine,Raw.advance,at52];rfl
  have fid : e.live.fid = 7 := rfl
  simp only [find,free,pc,fid,beq_self_eq_true]
  rfl

#print axioms foundCounter
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
