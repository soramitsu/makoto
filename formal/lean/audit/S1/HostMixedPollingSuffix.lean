import HostMixedPollingClosed

/-! Check the counter update and identify the point where
    the shared launch path starts on a successful accept. -/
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
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


def compareLimit : Schema.Rvalue :=
  .Binary .Lt (.Copy 22) (.Const (.Int "18446744073709551615" .U64))

def increment : Schema.Rvalue := .Binary .Add (.Copy 22) (.Const (.Int "1" .U64))

def increase (u : Schema.Span) : Raw.Block := [⟨.Let 30 increment,47,u⟩]

def retain (v : Schema.Span) : Raw.Block := [⟨.Let 30 (.Use (.Copy 22)),48,v⟩]

def counterOps : Raw.Block → Option (Schema.Span × Schema.Span)
  | [⟨.Let 29 (.Binary .Lt (.Copy 22) (.Const (.Int "18446744073709551615" .U64))),45,_⟩,
     ⟨.If (.Copy 29)
       [⟨.Let 30 (.Binary .Add (.Copy 22) (.Const (.Int "1" .U64))),47,u⟩]
       [⟨.Let 30 (.Use (.Copy 22)),48,v⟩],46,_⟩,
     ⟨.Assign ⟨22,[]⟩ (.Copy 30),49,_⟩,
     ⟨.Call (some 31) (.Fn 32) [.Shared ⟨12,[]⟩] [],50,_⟩] => some (u,v)
  | _ => none

def suffix (p : Schema.Program) :=
  p.fns[10]?.any fun f =>
    decide ("18446744073709551615".toInt? = some 18446744073709551615) &&
    Calls.writable f 22 && field f 29 .Bool && field f 30 (.Int .U64) && f.body.any fun body =>
      (Raw.Retry.listener body).any fun l => (counterOps ((l.body.drop 7).take 4)).isSome

structure Tail (f : Func) (l : Raw.Loop) (u v : Schema.Span) : Prop where
  count : field f 22 (.Int .U64) = true
  parsed : "18446744073709551615".toInt? = some 18446744073709551615
  writable : Calls.writable f 22 = true
  ready : field f 29 .Bool = true
  result : field f 30 (.Int .U64) = true
  test : At l 7 45 (.Let 29 compareLimit)
  branch : At l 8 46 (.If (.Copy 29) (increase u) (retain v))
  assign : At l 9 49 (.Assign ⟨22,[]⟩ (.Copy 30))
  shared : At l 10 50 (.Call (some 31) (.Fn 32) [.Shared ⟨12,[]⟩] [])

theorem tailOf (source : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : suffix p = true) : ∃ u v, Tail f l u v := by
  simp only [suffix,source.fn,Option.any_some,source.program,loop,Bool.and_eq_true,
    Option.isSome_iff_exists,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨parsed,writable⟩,test⟩,result⟩,⟨u,v⟩,seen⟩ := ok
  refine ⟨u,v,source.countType,parsed,writable,test,result,?_,?_,?_,?_⟩
  all_goals
    unfold counterOps at seen
    split at seen <;> try contradiction
    rename_i hit
    cases seen
  · have found := congrArg (fun xs : Raw.Block => xs[0]?) hit
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[1]?) hit
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[2]?) hit
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[3]?) hit
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩

#print axioms tailOf
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
