import HostMixedShutdownWritebackCall

/-! Lift the same successful shift invocation that provides the
    certified suffix, including the checked release of its loan. -/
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

def init (code : Raw.Block) : Config := ⟨Raw.start machine 6 code,[],0⟩

theorem reference [Meaning] (room : 0 < h.room)
    (target : EchoWriteback.Target p f) (bodyAt : f.body = some code)
    (move : EchoWriteback.Moved p f h.live h.input t xs ys n k)
    (safe : Safe p g f worker (context saved body inner j h t xs.length w))
    (observe : Samples p g worker (entered (context saved body inner j h t xs.length w) code)
      (localData (context saved body inner j h t xs.length w) f xs k n) first)
    (quiet : Quiet p g worker (entered (context saved body inner j h t xs.length w) code)
      (localData (context saved body inner j h t xs.length w) f xs k n) first)
    (paid : Credit p worker (entered (context saved body inner j h t xs.length w) code) first) :
    let x := context saved body inner j h t xs.length w
    let initial := entered x code
    let before := localData x f xs k n
    Finished p g worker initial before first x
      (HostLive.Machine.put h (EchoWriteback.finish t ys)) initial before := by
  intro x initial before
  obtain ⟨b,fuel,out,ran,verified,_,collect,restore⟩ := move.invoked
  obtain ⟨_,resume⟩ := EchoWriteback.returned room target verified collect restore
  obtain ⟨g,c,s,⟨deep,fn,start,_,prepared⟩,exec⟩ := Calls.opened ran
  cases Option.some.inj (target.found.symm.trans fn)
  have top : c = init code := by simpa [Raw.beginAt,target.found,bodyAt,init] using start.symm
  subst c
  have firstStore : s = Goal.loaded f (EchoShiftInput.args xs k n) := (Calls.prepared prepared).1
  have ready := (Calls.prepared prepared).2.2.2.2.2
  subst s
  have sync := Calls.bootSynced (input := h.input) (f := f)
    (m := Goal.loaded f (EchoShiftInput.args xs k n)) deep start
  have boot (s : Store) : Calls.boot f 6 s b h.input = alone x b s := by
    simp [Calls.boot,alone,x,context,Calls.viewsOf,Calls.params,target.params,
      Calls.loansOf,Calls.mutsOf]
  rw [boot] at exec sync
  have enteredHere : real x (init code) = initial := by
    simp [init,real,Scan.Nested.Lift.embed,initial,entered]
  have log : Logged p g worker initial before first (real x (init code)) before first := by
    rw [enteredHere]
    exact .begin
  have credit : Credit p worker (real x (init code)) first := by
    rw [enteredHere]
    exact paid
  have replay := simulate target.found safe observe quiet sync exec resume rfl ready log credit
  rw [enteredHere] at replay
  exact replay

#print axioms reference
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
