import HostGrantedSeedPrefix
import HostIssuedPairSource

/-! A single check on the decoded entry supplies the initial frame
    and every early cut. All later running states use the recorded
    worker guarantee from the actual pair of archives. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated


variable {xf yf prelude : Bytes} {xs ys : List Bytes} {n : Nat} {x y : Ofuda.Files.Ledger}

def startup (bs : List UInt8) (pick : Profiles.Policy) (minimum slice : Nat) := do
  let (p,s) ← Entry.inspect bs
  let r ← starting p pick minimum slice s.first.before
  return (p,s,r)

theorem extracted (hit : startup bs pick minimum slice = some (p,s,r)) :
    Entry.inspect bs = some (p,s) ∧ starting p pick minimum slice s.first.before = some r := by
  simp only [startup,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,seen,_,start,rfl,rfl,rfl⟩ := hit
  exact ⟨seen,start⟩

theorem allGrants (hit : startup bs pick minimum slice = some (p,s,r)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧ Frames r ∧ r.tasks.next = 2 ∧
    ∀ o, Both o → let m := system p pick minimum slice o
      setup m s.first.before = some r ∧
      Tasks.Reachable m (Tasks.initial 10 s.first.before) (.running r) ∧
      RecordedAt m o s.first.before r := by
  obtain ⟨seen,start⟩ := extracted hit
  obtain ⟨owns,size,_⟩ := initialFrames start
  refine ⟨(Entry.exercised seen).1,owns,size,?_⟩
  intro o both m
  have init := (openedSeed start both).1
  have full := covered init both (.start owns)
  exact ⟨init,Sweep.project full.1,full⟩

theorem releasedPrefix
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : startup bs pick minimum slice = some (p,s,r)) (both : Both o)
    (parent : Returns (system p pick minimum slice o) r 1) :
    let m := system p pick minimum slice o
    Agreed bs p pick minimum slice o s ∧
    (∀ t, Tasks.Reachable m (Tasks.initial 10 s.first.before) (.running t) →
      BalanceAt m o s.first.before t) ∧
    ∀ t, Tasks.Reachable m (.running r) (.running t) → RecordedAt m o s.first.before t := by
  obtain ⟨seen,start⟩ := extracted hit
  obtain ⟨agreed,owners⟩ := releasedPairs (pick := pick) (minimum := minimum) (o := o) ok seen
  have init := (openedSeed start both).1
  have law := maintained both init owners parent
  exact ⟨agreed,complete start both law,every init both law⟩

#print axioms extracted
#print axioms allGrants
#print axioms releasedPrefix
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
