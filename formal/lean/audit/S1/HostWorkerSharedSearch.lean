import HostWorkerSharedAdjusted

/-! Search and replay take the same first two steps. At the close
    site the successor cursor points to the scalar copy. -/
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

theorem nextSearch {c e : Config} {m u : Mem} {n fuel turn : Nat}
    (ok : run p g b (n+1) c m = some (e,u))
    (who : c.live.fid = 7)
    (atPC : Raw.Full.place Raw.machine c.live.stack = 50 ∨
      Raw.Full.place Raw.machine c.live.stack = 51)
    (more : ∀ (a : Raw.Advice) (v : Mem), (Raw.step Raw.machine p b a c).status = .running →
      run p g b n (Raw.step Raw.machine p b a c).state v = some (e,u) →
      find p g b fuel (turn+1) (Raw.step Raw.machine p b a c).state v = some (.add 2)) :
    find p g b (fuel+1) turn c m = some (.add 2) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    Bool.not_eq_true'] at ok
  obtain ⟨_,⟨_,free⟩,hit⟩ := ok
  split at hit <;> try contradiction
  rename_i v a key
  split at hit <;> try contradiction
  rename_i step
  have go := more a v step hit
  rcases atPC with at50|at51
  · simp only [find,free,who,at50,key,step,guard,Option.bind_eq_bind,pure,ite_true,
      Option.bind_some,beq_self_eq_true,Bool.not_false,go]
  · simp only [find,free,who,at51,key,step,guard,Option.bind_eq_bind,pure,ite_true,
      Option.bind_some,beq_self_eq_true,Bool.not_false,go]

theorem firstClose (sites : EchoClose.Bundle p g loc body.code counter)
    {a : Raw.Advice} (room : 18 ≤ b.steps) :
    (Raw.step Raw.machine p b a (EchoStart.cursor w.ctrl.saved 17 body.outside)).state =
      EchoStart.cursor w.ctrl.saved 18 [.block ⟨body.code,5⟩] := by
  have shape := sites.shape
  simp only [EchoClose.layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at shape
  obtain ⟨_,h,found,⟨op,_⟩,_⟩ := shape
  have leaf := (HostDispatch.metadataIff.mp op).2.1
  have at50 : body.code[4]? = some ⟨EchoClose.close,50,loc 50⟩ := fetchedAt sites 0
  cases bad : a.failed <;> cases wait : a.switches <;>
    simp only [EchoStart.cursor,EchoStart.Body.outside,Raw.step,Raw.dispatch,
      Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
      ite_false,Bool.false_eq_true,at50,Raw.plan,Raw.act,
      EchoClose.close,Raw.invoke,found,leaf,bad,wait,ite_true,Nat.not_lt_of_ge room] <;> rfl

#print axioms nextSearch
#print axioms firstClose
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
