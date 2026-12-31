import HostTypedForkEndData

/-! The parent's data guarantees follow from a checked call with one
    successful launch, a wait for this worker, and an ordinary return.
    The result has the original parameter ledger, including shared
    parameters, and runs on both scheduler cursors for every seed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {f : Func}
    {cfg mid last start : Raw.Config Raw.Window} {s t m : Calls.State}
    {tr : Spawn.Transfer} {h : Rejoin.Handle} {i n k j fid dst : Nat}
    {store : Store} {args : List Raw.Full.Value} {seed : Seed}
    {input : Calls.Oracle} {out worker : Calls.Good}


variable {bs : List UInt8} {sizes : Sizes} {result : JoinResults}

theorem callerEnd (began : Calls.Begins p fid args b f start store)
    (first : Live Raw.machine Calls.engine p f b i start (Calls.boot f fid store b input) cfg s)
    (caller : Caller Raw.machine p b (solo seed cfg) f tr cfg mid last s m t h n k dst)
    (install : Rejoin.Installed p t tr dst worker (Rejoin.write t dst worker))
    (same : (Calls.engine.books (Rejoin.write t dst worker)).Perm (Calls.engine.books s))
    (done : drive Raw.machine Calls.engine p f b j
      (awake p b last worker.state.ticks) (Rejoin.write t dst worker) = .success out) :
    Ensures p fid f args b out input := by
  obtain ⟨_,perm,_,_,sync⟩ := Calls.reached began first
  have correct := (Raw.Full.correct Calls.lawful install.distinct done).2.2.2.1
  have frames := (Frame.live first).trans ((caller.frame install).trans (Calls.runKeeps done))
  have within := outer (caller.synced sync worker) done
  apply assembled began frames _ within
  refine ⟨correct.1,correct.2.1,?_,correct.2.2.2.1,?_⟩
  · rw [(Calls.bootFirst began.2.2.2.2).1]
    exact correct.2.2.1.trans (same.trans perm)
  · have empty : Calls.engine.gone (Calls.boot f fid store b input) = [] := by
      rw [(Calls.prepared began.2.2.2.2).1]
      rfl
    rw [empty]
    exact List.nil_suffix

theorem ensured (ok : verify bs b args input sizes = some (p,fid,result)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some fid ∧
    (∀ seed, Both p fid b seed result.parent result.worker) ∧
    ∃ f, p.fns[fid]? = some f ∧ Ensures p fid f args b result.parent input := by
  obtain ⟨decoded,entry,full⟩ := verified ok
  obtain ⟨_,f,_,_,_,_,_,_,_,_,_,_,_,began,first,caller,install,same,_,_,done⟩ := full 0
  exact ⟨decoded,entry,fun seed => (full seed).1,f,began.2.1,
    callerEnd began first caller install same done⟩

#print axioms callerEnd
#print axioms ensured
end Makoto.S1.Cooperative.Network.Typed.Fork
