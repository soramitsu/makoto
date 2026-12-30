import HostMixedShutdownSenderContext

/-! The returned count and the mutable acknowledgement are both
    delivered to the suspended caller. The sender releases one
    stack slot no matter how much spare depth the caller had. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
variable {base : Meaning} {fuel : Nat} {out : Nested.Answer}

theorem resumes (fn : p.fns[5]? = some sender) (room : 0 < h.room)
    (got : Nested.Sent p z sent record out)
    (write : Calls.resume {h.live with store := EchoReceive.put t 26 Raw.Full.empty}
      (some 27) [(some ⟨26,[]⟩,record)] (number sent .Usize) =
      some (EchoFrameCall.restored t record sent))
    (same : out.memory.calls.input = h.input) :
    Nested.Resumes p (context saved body inner j h t) out
      (data h (EchoFrameCall.restored t record sent) z) := by
  have good := got.finish
  simp only [Calls.finish,got.fid,fn,Bool.and_eq_true] at good
  rw [← got.value] at write
  have state := got.world
  subst z
  simp only [Nested.Resumes,Nested.memory,context,Calls.answer,got.fid,fn,got.views,got.collect,
    got.clear,List.isEmpty_nil,good.1.2,good.2.1,write,same,show h.room-1+1 = h.room by omega,
    Bool.and_true,must,require,bind,Except.bind,pure,Except.pure,if_true]
  simp only [EchoReceive.put,got.retired,List.nil_append,data,HostLive.Machine.put]
  rfl

theorem result (fn : p.fns[5]? = some sender) (bodyAt : sender.body = some code)
    (checked : function p sender = true) (sig : EchoFrameCall.sendOK p sender = true)
    (room : 0 < h.room) (depth : 0 < b.depth)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true)
    (prog : Worker.Progress p sender conn base emptyObs h.input b fuel w xs k z sent record)
    (write : Calls.resume {h.live with store := EchoReceive.put t 26 Raw.Full.empty}
      (some 27) [(some ⟨26,[]⟩,record)] (number sent .Usize) =
      some (EchoFrameCall.restored t record sent)) :
    let x := context saved body inner j h t
    Result p g worker x (entered x code) (sending h sender t conn xs k w)
      (data h (EchoFrameCall.restored t record sent) z) := by
  letI := base
  obtain ⟨c,out,atStart,prep,ran,done⟩ := Nested.senderReturn sig prog
  have began : Calls.Begins p 5 (EchoSend.args conn xs k) b sender c
      (Nested.senderStore sender conn xs k) := by
    refine ⟨depth,fn,atStart,?_,prep⟩
    rw [← Raw.initial Raw.machine,atStart]
    rfl
  have inv := StaticFlow.entered checked began h.input
  simp only [Raw.beginAt,fn,bodyAt,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at atStart
  subst c
  let initial : Mem :=
    ⟨Calls.boot sender 5 (Nested.senderStore sender conn xs k) b h.input,w.world,w.tape⟩
  have shape : Calls.shape p initial.calls = true :=
    (Calls.bootShape (g := sender) fn).trans (Calls.prepared prep).2.2.2.2.2
  intro x
  have start : sending h sender t conn xs k w = Nested.memory x initial := by
    simp only [sending,Nested.memory,initial,Calls.boot,(Nested.senderSlots sig).1]
    rfl
  have eq : entered x code = Nested.embed x ⟨Raw.start Raw.machine 5 code,[],0⟩ := by
    simp only [entered,Nested.embed,Parser.Offset.embed,Nat.zero_add]
  rw [start,eq]
  exact simulate (m := initial) (safe room ready) inv rfl rfl rfl shape ran
    (resumes fn room done write)

#print axioms resumes
#print axioms result
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
