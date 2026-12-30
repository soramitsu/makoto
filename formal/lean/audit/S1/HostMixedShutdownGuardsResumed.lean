import HostMixedShutdownGuardsRestore
import HostMixedShutdownGuardsScanner

/-! The saved service caller has id 7, so a parser-only trail
    cannot continue after the first return to that caller. Restore
    its exact observations, with neither loop freshly initialized. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {q z w : Mutex.Start} {g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {store : Full.Store}
open Continuous.Duration.SharedEntry (frameState used)
open Continuous.Duration.SharedEntry.Walk.Scan (Restart resumed)
variable {code : Block} {origin : Caller} {initialState : Config Window}
    {data : Mem} {start : Watch}

theorem Recorded.caller
    (past : Recorded p g b initialState data start c m s)
    (saved : origin.held (erase machine initialState).saved start.callers)
    (different : origin.frame.fid ≠ 20) :
    origin.kept (erase machine c) s := by
  induction past with
  | begin => exact .inl saved
  | @extend c d m u s r a past actor hit go same seen ih =>
    have prior : origin.held (erase machine c).saved s.callers := by
      rcases ih with kept|⟨eq,_⟩
      · exact kept
      exact False.elim (different (eq.symm.trans actor))
    have running : (Raw.step source p b a (erase machine c)).status = .running := by
      rw [← simulation machine]
      exact go
    have out := Caller.step prior running seen
    rw [← simulation machine,observe,same] at out
    exact out

def draining (n : Nat) : Watch := ⟨[.seen (.drain n),.seen (.receive 0)],[[]]⟩

theorem resumedReady
    (ready : Ready p b (parser (used w x)) (frameState w x body inner frame code store).active)
    (obs : Samples p g b (frameState w x body inner frame code store) (parser (used w x)))
    (back : Restart p g b (frameState w x body inner frame code store) w x body inner store j) :
    Ready p b (draining (used w x)) (resumed w x body inner store j) := by
  obtain ⟨_,bound,paid⟩ := ready
  obtain ⟨r,t,past,left,still⟩ := obs.remaining back.trail .begin bound paid
  let origin : Caller := ⟨eraseFrame machine (Positive.pending body inner),
    w.ctrl.saved.map (eraseFrame machine),draining (used w x)⟩
  have kept := past.caller (origin := origin) ⟨[],[],rfl,rfl,rfl⟩ (by change 7 ≠ 20;decide)
  rcases kept with ⟨frames,_,same,_,_⟩|⟨_,restored⟩
  · change origin.below = frames ++ origin.frame :: origin.below at same
    have lengths := congrArg List.length same
    simp only [List.length_append,List.length_cons] at lengths
    omega
  rw [restored] at left
  exact ⟨_,left,still⟩

#print axioms Recorded.caller
#print axioms resumedReady
end Makoto.S1.Raw.EchoBudget.Guards
