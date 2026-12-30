import HostMixedShutdownWritebackReference
import HostMixedShutdownShiftSamples

/-! On an exact send the decoded shift runs on the same clock,
    releases the array and restores the suspended guard samples.
    The prepared input and final suffix use the same worker store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {xs ys : List Int} {h : Calls.State} {w : IOState emptyObs}
    {code : Raw.Block} {start leave : Span}
open EchoWriteback (Entry Slots atSlot)
open EchoReceive (put putOther)

theorem restored (past : Logged p g worker (entered (context saved body inner j h t xs.length w) code)
      before (suspended first) (returned saved body inner n) m view)
    (paid : Credit p worker (returned saved body inner n) view) :
    Credit p worker (returned saved body inner n) first := by
  let origin : Caller := ⟨Raw.eraseFrame machine (Complete.pending body inner 16),
    saved.map (Raw.eraseFrame machine),first⟩
  have kept := past.caller (origin := origin) ⟨[],[],rfl,rfl,rfl⟩ (by change 7 ≠ 6;decide)
  rcases kept with ⟨frames,_,same,_,_⟩|⟨_,eq⟩
  · change origin.below = frames ++ origin.frame :: origin.below at same
    have lengths := congrArg List.length same
    simp only [List.length_append,List.length_cons] at lengths
    omega
  rw [eq] at paid
  exact paid

theorem runShift [Meaning] (shifts : EchoTyped.Shifts p) (ok : check p = true)
    (flow : Raw.EchoBudget.Guards.ShiftLoop.valid p = true) (source : Nested.After.Source inner start leave)
    (write : EchoWriteback.Site p g f start leave) (who : EchoReceive.Caller p g h)
    (room : 0 < h.room) (buf : EchoBuffer.Ready xs n)
    (entry : EchoWriteback.Entry s xs n k k acc) (counted : EchoWriteback.Counted s t xs n k k acc)
    (ready : alignedService p g worker (shiftAt saved body inner j) (data h t w) = true)
    (paid : Credit p worker (shiftAt saved body inner j) view) :
    ∃ ys tick, EchoBuffer.Shift p h.input xs n k ys ∧
      EchoWriteback.Moved p f h.live h.input t xs ys n k ∧
      j+1 < tick ∧ tick ≤ worker.steps ∧
      let d := returned saved body inner tick
      let m := data h (EchoWriteback.finish t ys) w
      Passage p g worker (shiftAt saved body inner j) (data h t w) d m ∧
      alignedService p g worker d m = true ∧ Credit p worker d view := by
  have slot := write.target.found
  obtain ⟨_,code,atFn,fn,_⟩ := buf.shift shifts entry.inside
  cases Option.some.inj (slot.symm.trans atFn)
  obtain ⟨ys,shifted,bytes⟩ := EchoBuffer.shiftRun buf shifts entry.inside h.input
  have move := (EchoWriteback.advance who write.access write.target entry counted buf shifted w.world w.tape).1
  have safe := safe room who write.target buf.sized ready
  let x := context saved body inner j h t xs.length w
  let m := localData x f xs k n
  have actor : m.calls.live.fid = 6 := rfl
  have lower : ∃ prior tail, x.caller :: x.below = prior :: tail ∧ prior.fid = 7 :=
    ⟨_,_,rfl,rfl⟩
  have one : m.calls.live.store.locals[1]? = some (number k .Usize) := rfl
  have two : m.calls.live.store.locals[2]? = some (number n .Usize) := rfl
  have observe : Samples p g worker (entered x code) m (suspended view) :=
    Raw.EchoBudget.Guards.ShiftLoop.samples flow slot fn actor lower entry.inside buf.fits one two
  have quiet : Quiet p g worker (entered x code) m (suspended view) :=
    Raw.EchoBudget.Guards.ShiftLoop.quiet flow slot fn actor lower entry.inside buf.fits one two
  obtain ⟨first,credit⟩ := call source who room ok write.target fn counted ready paid
  obtain ⟨tick,r,after,bound,past,left,path⟩ := reference room write.target fn move safe observe quiet credit
  refine ⟨ys,tick,shifted,move,after,bound,first.chain path,
    during who ready (completed who bytes (activeType who ready)),?_⟩
  exact restored past left

#print axioms restored
#print axioms runShift
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
