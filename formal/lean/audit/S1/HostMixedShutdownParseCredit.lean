import HostMixedShutdownParseRange
import HostMixedShutdownGuardsResumed

/-! The parser's progress facts apply to a worker at any paid
    occurrence of the frame call. Transfer remaining credit along
    its actual trace and restore the original caller's samples. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem sampleAt {p : Schema.Program} {g f : Func} {c : Config Window} {h : Watch}
    {m u : Mem} {a : Advice} (actor : c.live.fid = 20)
    (valid : At p f (erase machine c) m h)
    (hit : effectAt machine Continuous.eng p g m c.live.stack = .ok ⟨u,a,none⟩) :
    ∃ r, h.check p (erase machine c) m.calls.live.store a = some r := by
  obtain ⟨_,_,phase,shape,facts⟩ := valid
  have actual : effectAt source Continuous.eng p g m (erase machine c).live.stack =
      .ok ⟨u,a,none⟩ := by
    change effectAt source _ _ _ _ (c.live.stack.map (eraseCont machine)) = _
    rw [(fetching ..).1]
    exact hit
  unfold Watch.check
  generalize eq : (erase machine c).live.stack = stack at shape actual ⊢
  cases shape with
  | done | top | body => exact ⟨_,rfl⟩
  | @next x y xs tail code rest =>
    cases xs with
    | nil => exact ⟨_,rfl⟩
    | cons stmt more => simp only; split <;> exact ⟨_,rfl⟩
  | head good rest =>
    by_cases yes : a.condition = true
    · rw [effectAt,good.flag] at actual
      obtain ⟨_,_,_,_,here,next,read,_⟩ := observed facts actual yes
      have fid : (erase machine c).live.fid = 20 := actor
      simp [yes,good.site,good.flag,fid,here,read,next,guard]
    simp [yes]

#print axioms sampleAt
end Makoto.S1.Raw.EchoBudget.Guards.FrameLoop

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller Recorded)
open Raw (erase machine)
open EchoStart (cursor)
open EchoFrameCall (headState checkOp awaitFrame frameOp)
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame sender : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w : IOState emptyObs}
    {code : Raw.Block} {sp : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {bs : List UInt8}
open Raw.EchoBudget.Guards.FrameLoop (At invariant sampleAt)
variable {initial c d e : Config} {before m u v : Mem} {first : Watch}

theorem remaining (start : At p frame (erase machine initial) before first)
    (path : Scan.Nested.Trail p g b c m e v)
    (past : Recorded p g b initial before first c m view)
    (paid : Credit p b c view) :
    ∃ r, Recorded p g b initial before first e v r ∧ Credit p b e r := by
  induction path generalizing view with
  | stop => exact ⟨view,past,paid⟩
  | @next c d e m u v a ready actor room hit go same rest ih =>
    obtain ⟨r,seen⟩ := sampleAt actor (invariant start past actor) hit
    exact ih (.extend past actor hit go same seen) (paid.advance hit go same seen)

theorem restored {origin : Raw.Frame Raw.Window} {more : EchoStart.Saved}
    {last : Watch}
    (past : Recorded p g b initial before (suspended view) e v last)
    (first : initial.saved = origin::more) (id : origin.fid = 7)
    (shorter : e.saved = more) (paid : Credit p b e last) : Credit p b e view := by
  let caller : Caller := ⟨Raw.eraseFrame machine origin,more.map (Raw.eraseFrame machine),view⟩
  have kept := past.caller (origin := caller) (by
    simp only [erase,first,List.map_cons]
    exact ⟨[],[],rfl,rfl,rfl⟩) (by change origin.fid ≠ 20;omega)
  rcases kept with ⟨frames,_,same,_,_⟩|⟨_,eq⟩
  · simp only [erase,shorter] at same
    change caller.below = frames ++ caller.frame :: caller.below at same
    have lengths := congrArg List.length same
    simp only [List.length_append,List.length_cons] at lengths
    omega
  rw [eq] at paid
  exact paid

#print axioms remaining
#print axioms restored
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
