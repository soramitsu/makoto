import HostGrantedRefusalBranches
import HostGrantedRefusalTime

/-! Read both architectures and one original handoff. A finite
    deadline is valid exactly for the two bounded refusals. -/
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


theorem deadline
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10))
    (hit : allInputs bs pick minimum slice = some (p,s,r))
    (o : Heap.Oracle) (test : Raw.Full.Value → Prop) (k : Nat) :
    Tasks.Bound.finishes (system p pick minimum slice o) test k
        (Tasks.initial 10 s.first.before) ↔
      ¬ Both o ∧ Refusal.budget o ≤ k ∧ test (number 2 .U8) := by
  obtain ⟨init,paid⟩ := branches hit
  by_cases both : Both o
  · exact iff_of_false ((noReturn ok init both).2 test k) (fun h => h.1 both)
  rw [and_iff_right both]
  exact Refusal.exactTime (Refusal.pinned o) (Tasks.Selection.Terminal.Search.start _ _)
    (Refusal.observed paid both) test k

def qualify (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (prelude : Bytes) (depth budget slice n : Nat) (pick : Profiles.Policy) (minimum : Nat) := do
  let (p,packet,ids,x,y,fid) ← WindowsPair.release bs xf xs yf ys prelude depth budget slice n
  guard (ids == [10] && fid == 10)
  let (_,s,r) ← allInputs bs pick minimum slice
  return (p,packet,x,y,s,r)

theorem qualifyIff :
    qualify bs xf xs yf ys prelude depth budget slice n pick minimum =
      some (p,packet,x,y,s,r) ↔
    WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10) ∧ allInputs bs pick minimum slice = some (p,s,r) := by
  constructor
  · intro h
    simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨_,_,_,_,_,_,ok,_,⟨rfl,rfl⟩,other,_,_,tested,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    have seen := (extracted (uncappedIff.mp (branches tested).1).1).1
    have read := (Transcript.checked (supportedListener ok).1).1
    have same := (Raw.uniqueAt read other).mp ((Entry.exercised seen).1 other |>.mpr rfl)
    exact ⟨ok,same ▸ tested⟩
  rintro ⟨ok,run⟩
  simp [qualify,ok,run,guard]

#print axioms deadline
#print axioms qualifyIff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
