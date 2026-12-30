import HostMixedPollingControl

/-! Recover the seven common polling instructions and their
    types from the loop that the parent actually enters. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}

def check (p : Schema.Program) :=
  p.fns[10]?.any fun f =>
    field f 23 .Bool && field f 24 .Bool && field f 25 .Bool &&
    field f 26 (.Int .I64) && field f 27 (.Int .I64) && field f 28 .Bool &&
    EchoParent.acceptOK p f && f.body.any fun body =>
      (Raw.Retry.listener body).any fun l => (EchoParent.loop (l.body.take 7)).isSome

def At (l : Raw.Loop) (i k : Nat) (kind : StmtKind) :=
  ∃ loc, l.body[i]? = some ⟨kind,k,loc⟩

structure Script (p : Schema.Program) (f : Func) (l : Raw.Loop) (mark : Spans) : Prop where
  bounded : field f 23 .Bool = true
  stop : field f 24 .Bool = true
  full : field f 25 .Bool = true
  status : field f 26 (.Int .I64) = true
  socket : field f 27 (.Int .I64) = true
  retry : field f 28 .Bool = true
  host : EchoParent.acceptOK p f = true
  test : At l 0 33 (.Let 23 (testZero .Ne))
  choice : At l 1 34 (.If (.Copy 23) (onCode mark) (offCode mark))
  skip : At l 2 38 (.If (.Copy 24) (doneCode mark) [])
  call : At l 3 40 acceptOp
  copy : At l 4 41 (.Let 27 (.Use (.Copy 26)))
  sign : At l 5 42 (.Let 28 (negative 27))
  branch : At l 6 43 (.If (.Copy 28) (retryCode mark) [])

theorem read {kind : StmtKind} (seen : EchoParent.loop (l.body.take 7) = some mark)
    (below : i < 7) (item : (EchoParent.loopOps mark)[i]? = some (k,kind)) :
    At l i k kind := by
  rw [← EchoParent.loopExact seen] at item
  simp only [EchoParent.kinds,List.getElem?_map,List.getElem?_take,if_pos below,
    Option.map_eq_some_iff] at item
  obtain ⟨⟨kind',k',loc⟩,site,eq⟩ := item
  cases eq
  exact ⟨loc,site⟩

theorem script (source : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : check p = true) : ∃ mark, Script p f l mark := by
  simp only [check,source.fn,Option.any_some,source.program,loop,Bool.and_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,host⟩,mark,seen⟩ := ok
  refine ⟨mark,a,b,c,d,e,g,host,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals exact read seen (by decide) rfl

theorem start (base : Frame p f a) (live : Local p f s fd cap)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (paid : n < b.steps) (fresh : Bool) :
    Lead p b f [32,0,32] (Mutex.movedTo a (loopAt body l fresh n) s)
      (Mutex.movedTo a (cursor l.body 0 (spine body l) (n+1)) s) := by
  obtain ⟨loc,site⟩ := src.test
  apply beginLoop base live loop paid
  simp only [sharedCopy,Mutex.movedTo,cursor,Raw.machine,Raw.advance,site]
  rfl

#print axioms read
#print axioms script
#print axioms start
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
