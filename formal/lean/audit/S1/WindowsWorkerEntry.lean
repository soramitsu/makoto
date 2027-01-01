import WindowsWorkerReplay

/-! Replay from the actual entry. Retain the split of the answer list so
    that both the join and the final caller post-state refer to this run. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {code : Codes Raw.Full.Value}
    {cfg last : Raw.Config Raw.Window} {xs : List (Network.Answer Raw.Full.Value)}
    {input : Calls.Oracle}

open Lifecycle.Windows

def FromEntry (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (sizes : Sizes)
    (seed : Seed) (code : Codes Raw.Full.Value) (result : JoinResults) :=
  ∃ (early : List (Network.Answer Raw.Full.Value)) (cfg last : Raw.Config Raw.Window)
      (xs : List (Network.Answer Raw.Full.Value)) (fid : Nat),
    let x := solo (V := Raw.Full.Value) seed cfg
    let trace := early ++ (Replies xs 2 result.worker ++
      supply unit result.parent.value result.parent.choices)
    early.length = sizes.prefixSteps ∧ xs.length = sizes.beforeArm + 1 + sizes.beforeJoin ∧
    run Raw.machine p b code (initial Raw.machine p entry seed) early = x ∧
    JointRun (entry := entry) p b code x cfg last xs fid result.worker early.length ∧
    Collected [] 2 1 result.worker.value ∧
    Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.machine p b code (initial Raw.machine p entry seed) trace) ∧
    Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.source p b code (initial Raw.source p entry seed) trace)

variable {bs : List UInt8} {entry depth : Nat} {sizes : Sizes} {result : JoinResults}
    {args : List Raw.Full.Value}

theorem exitReplay {seed : Seed} {early : List (Network.Answer Raw.Full.Value)}
    {f : Func} {u : Calls.State}
    (arrived : run Raw.machine p b code (initial Raw.machine p entry seed) early = solo seed cfg)
    (awakeNow : AtReturn (solo seed cfg) p b last result.worker
      (run Raw.machine p b code (solo seed cfg) (Replies xs 2 result.worker)))
    (tail : Raw.Full.drive Raw.machine Calls.engine p f b sizes.afterFuel
      (awake p b last result.worker.state.ticks) u = .success result.parent) :
    let trace := early ++ (Replies xs 2 result.worker ++
      supply unit result.parent.value result.parent.choices)
    Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.machine p b code (initial Raw.machine p entry seed) trace) ∧
    Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.source p b code (initial Raw.source p entry seed) trace) := by
  have done := resumed awakeNow tail code
  obtain ⟨who,_,_,_,log,gone,_⟩ := awakeNow
  let trace := early ++ (Replies xs 2 result.worker ++
    supply unit result.parent.value result.parent.choices)
  have finalRun : Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.machine p b code (initial Raw.machine p entry seed) trace) := by
    simp only [trace,run,List.foldl_append] at arrived ⊢
    unfold run at done who log gone
    have next : (solo (V := Raw.Full.Value) seed cfg).pool.next = 2 := rfl
    rw [next] at log gone
    rw [arrived,done]
    simp only [show (solo (V := Raw.Full.Value) seed cfg).pool.current.id = 1 from rfl,
      show (solo (V := Raw.Full.Value) seed cfg).pool.log = [] from rfl] at who log
    simp [Exits,finished,finish,who,log,gone]
  have other := observed finalRun
  rw [Network.execution,Network.start] at other
  exact ⟨finalRun,other⟩

theorem fromEntry
    (ok : verify bs b args input sizes = some (p,entry,result))
    (checked : Registry.check bs depth entry = some p)
    (seed : Seed) (code : Codes Raw.Full.Value) :
    FromEntry p entry b sizes seed code result := by
  obtain ⟨_,f,q,u,cfg,s,t,tr,dst,last,mid,m,h,began,front,caller,_,_,_,worker,tail⟩ :=
    (verified ok).2.2 seed
  obtain ⟨pre,size,top⟩ := Typed.live Calls.lawful (plain _ _ _) front code seed unit
  let early := pre.map (encode unit)
  have arrived : run Raw.machine p b code (initial Raw.machine p entry seed) early =
      solo seed cfg := by
    rw [Typed.start seed began.2.2.1]
    exact top
  obtain ⟨xs,len,path,time⟩ := callerPath caller code
  have joint := jointRun checked arrived path (Spawn.checked caller.read).command time worker
  obtain ⟨_,awakeNow,_,_,_,_,_,copy⟩ := show _ ∧ _ ∧ _ from joint
  exact ⟨early,cfg,last,xs,tr.fid,by simp [early,size],len,arrived,joint,
    copy [] Links.start (.nil _) rfl (by decide),exitReplay (sizes := sizes) (result := result) arrived awakeNow tail⟩

#print axioms exitReplay
#print axioms fromEntry
end Makoto.S1.Cooperative.Network.Typed.Fork
