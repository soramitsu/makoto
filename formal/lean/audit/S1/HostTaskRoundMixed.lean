import HostTaskRoundPlay

/-! Start from the exact release bytes and follow the execution
    to every accepted prefix, retaining returned worker slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {a : HostBox.Request emptyObs} {es xs ys : List Event}

def interleave (bs : List UInt8) (a : HostBox.Request emptyObs) (es : List Event) :
    Option (Schema.Program × Mutex.Table) := do
  let (p,r) ← release bs a []
  return (p,← runMix (fullDriver p a) r [] es)

theorem interleaved (ok : interleave bs a es = some (p,t)) :
    ∃ r, release bs a [] = some (p,r) ∧
      runMix (fullDriver p a) r [] es = some t ∧ Mixed (fullDriver p a) r [] es t := by
  obtain ⟨⟨program,r⟩,first,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,mixed,eq⟩ := Option.bind_eq_some_iff.mp last
  have eq' : some (program,z) = some (p,t) := eq
  cases eq'
  exact ⟨r,first,mixed,replayMix mixed⟩

theorem fromBytes (ok : interleave bs a es = some (p,t)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ Inventory t (account [] es) ∧
    ∃ q f c st, Dispatch.read bs a = .handoff q ∧ Opening p a q f c st ∧
      Reach p f a (tailDriver p a) (origin a f c st) (.jobs (.running t)) := by
  obtain ⟨r,first,_,path⟩ := interleaved ok
  obtain ⟨repr,run,_⟩ := complete first
  obtain ⟨z,g,c,s,start,opening,setup,trace⟩ := run.entry
  have read : Dispatch.read bs a = .handoff z := by
    have dec : Raw.decodeAll bs = some p := by
      simp only [release,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at first
      obtain ⟨_,dec,_,_,_,_,rfl,_⟩ := first
      exact dec
    simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.handoff.mpr ⟨g,c,s,opening⟩]
  exact ⟨repr,path.preserved run.workers,z,g,c,s,read,opening,opening.runs
    (Growth.append (Growth.append setup trace.endpoints.2.2.1) path.run)⟩

theorem interleave_cut (ok : interleave bs a (xs ++ ys) = some (p,t)) :
    ∃ mid, interleave bs a xs = some (p,mid) ∧ Inventory mid (account [] xs) ∧
      Mixed (fullDriver p a) mid (account [] xs) ys t ∧
      ∀ z, interleave bs a xs = some (p,z) → z = mid := by
  obtain ⟨r,first,playedAll,_⟩ := interleaved ok
  obtain ⟨mid,front,inv,back,_⟩ := runMix_cut playedAll (complete first).2.1.workers
  have hit : interleave bs a xs = some (p,mid) := by
    simp only [interleave,first,Option.bind_eq_bind,Option.bind_some,front,Option.pure_def]
  refine ⟨mid,hit,inv,replayMix back,?_⟩
  intro z ok'
  exact congrArg Prod.snd (Option.some.inj (ok'.symm.trans hit))

theorem issuedWorker (ok : interleave bs a (xs ++ .worker i :: ys) = some (p,t)) :
    ∃ mid next q, interleave bs a xs = some (p,mid) ∧
      WorkerMove (fullDriver p a) mid next i ∧ mid.tasks.read i = some (.live 14 q) ∧
      2 ≤ i ∧ i < 2 + grants (account [] xs) ∧ WorkerRow next i 14 := by
  obtain ⟨mid,front,inv,path,_⟩ := interleave_cut ok
  cases path with
  | worker step _ =>
    obtain ⟨low,high,⟨q,live⟩,row⟩ := step.selected inv
    exact ⟨mid,_,q,front,step,live,low,high,row⟩


#print axioms interleaved
#print axioms fromBytes
#print axioms interleave_cut
#print axioms issuedWorker
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
