import WindowsWorkerRecovery

/-! Use the identical input values, caller, capture, spawn and prefix for
    both possible replies. Launch failure has no worker answer to supply. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {input : Calls.Oracle}
variable {bs : List UInt8} {entry depth deniedFuel : Nat} {sizes : Sizes} {result : JoinResults}
    {args : List Raw.Full.Value} {refusal : Declined.Receipt Raw.Window}

def Alternatives (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (sizes : Sizes)
    (seed : Seed) (code : Codes Raw.Full.Value) (result : JoinResults)
    (r : Declined.Receipt Raw.Window) :=
  let x := solo (V := Raw.Full.Value) seed r.start
  ∃ (early xs : List (Network.Answer Raw.Full.Value)) (last : Raw.Config Raw.Window),
    early.length = sizes.prefixSteps ∧ xs.length = sizes.beforeArm + 1 + sizes.beforeJoin ∧
    run Raw.machine p b code (initial Raw.machine p entry seed) early = x ∧
    JointRun (entry := entry) p b code x r.start last xs r.capture.fid result.worker early.length ∧
    Recovery p entry b seed code early sizes.beforeArm r ∧
    let all := early ++ (Replies xs 2 result.worker ++
      supply unit result.parent.value result.parent.choices)
    Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.machine p b code (initial Raw.machine p entry seed) all) ∧
    Exits 1 2 result.parent.value result.parent result.worker
      (run Raw.source p b code (initial Raw.source p entry seed) all)

theorem alternatives
    (ok : verifyOutcomes bs depth b args input sizes deniedFuel = some (p,entry,result,refusal))
    (seed : Seed) (code : Codes Raw.Full.Value) :
    Alternatives p entry b sizes seed code result refusal := by
  obtain ⟨yes,_,_,q,u,s,began,front,body,no,read⟩ := branches ok
  obtain ⟨tr,mid,last,m,t,h,dst,caller,worker,tail⟩ := bodyChecked body seed
  cases Option.some.inj (caller.read.symm.trans read)
  obtain ⟨pre,size,top⟩ := Typed.live Calls.lawful (plain _ _ _) front code seed unit
  let early := pre.map (encode unit)
  have arrived : run Raw.machine p b code (initial Raw.machine p entry seed) early =
      solo seed refusal.start := by
    rw [Typed.start seed began.2.2.1]
    exact top
  obtain ⟨xs,len,path,time⟩ := callerPath caller code
  have joint := jointRun (windowsRun yes).2.1 arrived path (Spawn.checked read).command time worker
  refine ⟨early,xs,last,by simp [early,size],len,arrived,joint,recovery arrived no,?_⟩
  exact exitReplay (sizes := sizes) (result := result) arrived joint.2.1 tail

theorem windowsOutcomes [Goal.Meaning]
    (ok : verifyOutcomes bs depth b args input sizes deniedFuel = some (p,entry,result,refusal)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    p.fns[entry]? = some refusal.caller ∧ refusal.caller.ensures ≠ [] ∧
    (∀ seed code, Alternatives p entry b sizes seed code result refusal) ∧
    Goal.Promises p refusal.caller args result.parent.memory.live.store result.parent.value ∧
    Goal.Promises p refusal.caller args refusal.out.memory.live.store refusal.out.value := by
  obtain ⟨yes,fn,clauses,_⟩ := branches ok
  obtain ⟨unique,root,_,f,hit,_,nonempty,success⟩ := windowsPromise yes
  cases Option.some.inj (hit.symm.trans fn)
  exact ⟨unique,root,fn,nonempty,alternatives ok,success,(Post.promised clauses).2⟩

#print axioms alternatives
#print axioms windowsOutcomes
end Makoto.S1.Cooperative.Network.Typed.Fork
