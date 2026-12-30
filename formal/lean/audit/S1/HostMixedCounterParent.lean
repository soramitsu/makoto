import HostMixedCounterTwice

/-! Both publications leave the same parent and two occupied cells
    whenever both grants hold. Erase the auxiliary clock and answers
    from the continuation and expose the actual listener data. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}
    {g w : Schema.Func} {b : Raw.Budget} {o : Heap.Oracle}

def parentAt (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) : Mutex.Start :=
  ⟨OptionStep.frame body 17 (v.ctrl.ticks+10),
    HostBox.commit v.data ⟨j.rest,v.data.next+2,v.data.stock⟩,Mutex.Accept.fixed⟩

def launch (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) : Mutex.Table :=
  ⟨(freshTable (parentAt v j body)).tasks,
    (Tasks.Table.empty.push j.cell).push ⟨.atomic,3,EchoCounter.word 0⟩⟩

theorem frame (which : j.atSite = Decision.instruction) :
    let a := start p req r x q addr y j
    readyAt (code r x q) (a.ctrl.ticks+2) (output p req a) =
      parentAt (node req r x q addr y) j (code r x q) := by
  intro a
  have held : (readyAt (code r x q) (a.ctrl.ticks+2) (output p req a)).aux = Mutex.Accept.fixed := by
    funext i
    simp only [readyAt,output,a,start,yes,CellStep.installed,optionSlot,publishedAt,
      Constructor.result,published,registered,which,Decision.instruction,request,instruction,
      Constructor.Echo.mu,Constructor.Echo.word,setSlot,node,Mutex.Accept.fixed,EchoShared.install]
    by_cases x : i = 17
    · subst i; rfl
    by_cases k : i = 12
    · subst i; rfl
    by_cases m : i = 14
    · subst i; rfl
    by_cases n : i = 9
    · subst i; rfl
    by_cases u : i = 13
    · subst i; rfl
    by_cases v : i = 8
    · subst i; rfl
    simp [x,k,m,n,u,v]
    <;> rfl
  exact congrArg (fun aux => {parentAt (node req r x q addr y) j (code r x q) with aux}) held

#print axioms frame
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
