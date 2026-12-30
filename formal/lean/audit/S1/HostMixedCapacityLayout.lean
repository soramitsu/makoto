import HostMixedCounterCertificate
import HostTaskPositiveTrace

/-! Recover the waiter choice from the same body that allocated
    both cells. Check the destination types and task_current
    declaration before using either branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Positive (steps identify)
open EchoParent (SetupSpans noWake wake testZero currentOp)
open EchoReceive (numberLive bitLive numberFree bitFree putOther)
variable {p : Schema.Program} {f g : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a v w : Mutex.Start} {t : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {s s' : Store} {c c' : Raw.Config Raw.Window}

def checked (p : Schema.Program) :=
  Counter.checked p && EchoParent.current p &&
    (p.fns[10]?.any fun f => field f 18 .Bool && field f 19 (.Int .U64) &&
      field f 20 (.Int .U64) && field f 21 (.Int .U64) && field f 22 (.Int .U64) &&
      f.body.any fun body => (EchoParent.setup ((body.drop 17).take 4)).isSome)

structure Layout (p : Schema.Program) (f : Schema.Func) (body : Raw.Block) (z : SetupSpans) :
    Prop where
  fn : p.fns[10]? = some f
  program : f.body = some body
  counter : Counter.checked p = true
  task : EchoParent.current p = true
  guardType : field f 18 .Bool = true
  resultType : field f 19 (.Int .U64) = true
  taskType : field f 20 (.Int .U64) = true
  waiterType : field f 21 (.Int .U64) = true
  countType : field f 22 (.Int .U64) = true
  test : ∃ loc, body[17]? = some ⟨.Let 18 (testZero .Eq),25,loc⟩
  choose : ∃ loc, body[18]? = some ⟨.If (.Copy 18) (noWake z) (wake z),26,loc⟩
  waiter : ∃ loc, body[19]? = some ⟨.Let 21 (.Use (.Copy 19)),30,loc⟩
  count : ∃ loc, body[20]? = some ⟨.Let 22 EchoParent.zero,31,loc⟩

theorem layout (h : Context p req r x q addr cap) (ok : checked p = true) :
    ∃ z, Layout p r.parent (code r x q) z := by
  have exactBody : Limit.body r x = code r x q := by
    have kind := (Limit.site h.first h.ready h.second).2
    simp only [Limit.body,Header.block,code,h.tail,← kind]
    cases x.header.next
    rfl
  have body : r.parent.body = some (code r x q) := by
    rw [← exactBody,h.first.parent,h.second.tail]; rfl
  simp only [checked,Bool.and_eq_true,h.first.shape.caller,body,Option.any_some,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨check,task⟩,⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,z,read⟩ := ok
  refine ⟨z,h.first.shape.caller,body,check,task,a,b,d,e,f,?_,?_,?_,?_⟩
  all_goals
    unfold EchoParent.setup at read
    split at read <;> try contradiction
    rename_i seen
    cases read
  · have found := congrArg (fun xs : Raw.Block => xs[0]?) seen
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[1]?) seen
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[2]?) seen
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩
  · have found := congrArg (fun xs : Raw.Block => xs[3]?) seen
    simp only [List.getElem?_take,List.getElem?_drop] at found
    exact ⟨_,found⟩

#print axioms layout
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
