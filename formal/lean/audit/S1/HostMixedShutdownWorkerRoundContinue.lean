import HostMixedShutdownWorkerRoundNext

/-! Each positive receive in a later round has a strictly smaller
    remaining count. The two terminal guards and nonpositive reply
    need no recursive premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry
variable {f g frame sender : Func} {decl : Out} {body : EchoStart.Body}
    {sp : Span} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {loc : Nat → Span} {ops : EchoCounter.Site → Stmt} {x : Int} {z : Mutex.Start}



variable {a : Store} {ticks : Nat}

variable {bs : Host.Bytes} {index : Nat}
open Walk.Rounds (reentry)

theorem allAtStep [Meaning]
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (depth : 1 < worker.depth)
    (drain : Drain p f g decl body worker x y)
    (ok : Walk.Exit.checked p = true) (positive : 0 < n)
    (next : n < 1000000 → AllAt p f g decl body worker x y (n+1)) :
    AllAt p f g decl body worker x y n := by
  intro z q w call a bs index ticks s ready
  obtain ⟨kept,room⟩ := Walk.Rounds.budget (Walk.Exit.code point.worker ok) bundle ready
  have h := Walk.layout call point.worker bundle depth (by omega)
  by_cases more : n < 1000000
  · have fits := s.round.ready.fits
    by_cases less : index < 4096
    · obtain ⟨step,path⟩ := Walk.Rounds.space h s more less room
      refine prefixEval path (readAgain call point bundle layout accepted tested types depth drain
        positive more less step room ?_ (next more))
      intro nextStore
      exact Walk.Rounds.cycle point kept positive more rfl
    have eq : index = 4096 := by omega
    subst index
    obtain ⟨step,path⟩ := Walk.Rounds.capacity h s more room
    exact prefixEval path (finishRound call point.worker bundle layout accepted h step depth (by omega))
  obtain ⟨step,path⟩ := Walk.Rounds.limit h s more room
  exact prefixEval path (finishRound call point.worker bundle layout accepted h step depth (by omega))

theorem moreRounds [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (depth : 1 < worker.depth)
    (drain : Drain p f g decl body worker x y)
    (ok : Walk.Exit.checked p = true) : More p g worker w body x y := by
  have reaches : ∀ r n, 0 < n → 1000000 - n ≤ r → AllAt p f g decl body worker x y n := by
    intro r
    induction r with
    | zero =>
      intro n positive limit
      refine allAtStep point bundle layout accepted tested types depth drain ok positive ?_
      intro more
      omega
    | succ r ih =>
      intro n positive limit
      refine allAtStep point bundle layout accepted tested types depth drain ok positive ?_
      intro more
      exact ih (n+1) (by omega) (by omega)
  intro a bs index n ticks s positive ready
  exact reaches _ n positive (Nat.le_refl _) call s ready

#print axioms allAtStep
#print axioms moreRounds
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
