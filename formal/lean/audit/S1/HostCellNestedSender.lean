import HostCellNestedDrive
import HostCellNestedReturn

/-! Interpret a verified call of the sender on the original worker
    clock. On return, put the progress record in local 26 and the
    matching count in local 27 before exposing the worker again. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Parser (Cursor Frame)
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Complete (buffer io)
open Positive (used)
open Worker (IOState)
open Worker.Inner (Count)

def stack (v : Start) (body : EchoStart.Body) (inner : EchoHandoff.Inner) (s : Store) : Stack :=
  ⟨Complete.pending body inner 9,v.ctrl.saved,
    {v.data.host.calls.live with store := EchoReceive.put s 26 Raw.Full.empty},
    v.data.host.calls.saved,[(3,some ⟨26,[]⟩)],some 27,v.data.host.calls.room-1,v.ctrl.ticks+7⟩

def returned (v : Start) (s : Store) (record : Raw.Full.Value) (sent : Nat)
    (z : IOState emptyObs) : Mem :=
  ⟨HostLive.Machine.put v.data.host.calls (EchoFrameCall.restored s record sent),z.world,z.tape⟩

def start (g : Func) (w v : Start) (b : Raw.Budget) : Mem :=
  ⟨Calls.boot g 5 (senderStore g 1 (buffer w) (Parser.length w)) b v.data.host.calls.input,
    v.data.host.world,v.data.host.tape⟩

def layout (r : Positive.Suspended) : Bool :=
  let live := r.active.data.host.calls.live
  live.fid == 5 && live.views == [1] && live.back == [(3,some ⟨26,[]⟩)] &&
    live.dst == some 27 && r.active.data.host.calls.room == 0

def execute (p : Schema.Program) (r : Positive.Suspended) : Option Parser.Result := do
  guard (layout r)
  let f ← p.fns[5]?
  Parser.run p f (Raw.rank root.budget r.active.ctrl + 1) r.active.ctrl r.active.data.host

def action (p : Schema.Program) (r : Positive.Suspended) : Act :=
  match execute p r with
  | some (.returned c m) => .next (Parser.restore r c m)
  | some (.limit ..) => .fault .limit
  | none => .fault .invalid

variable {p : Schema.Program} {g : Func} {w v : Start} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {s t mid : Store} {out : SenderOut}
    {j l : Span} {base : Meaning} {b : Raw.Budget} {fuel sent : Nat}
    {record : Raw.Full.Value} {z : IOState emptyObs} {r : Positive.Suspended}
    {code : Raw.Block}

abbrev Counted (p : Schema.Program) (g : Func) (w v : Start) (j l : Span)
    (base : Meaning) (b : Raw.Budget) (fuel : Nat) (z : IOState emptyObs)
    (s mid : Store) (sent : Nat) (record : Raw.Full.Value) :=
  Count p g v.data.host.calls j l 1 base b fuel (io v) z
    s mid (buffer w) (used w) (Parser.length w) sent 0 record

theorem resumes (fn : p.fns[5]? = some g) (room : v.data.host.calls.room = 1)
    (count : Counted p g w v j l base b fuel z s mid sent record)
    (got : Sent p z sent record out) (same : out.memory.calls.input = v.data.host.calls.input) :
    Resumes p (stack v body inner s) out (returned v s record sent z) := by
  have good := got.finish
  simp only [Calls.finish,got.fid,fn,Bool.and_eq_true] at good
  have write := count.resume
  rw [← got.value] at write
  have state := got.world
  subst z
  simp only [Resumes,memory,stack,Calls.answer,got.fid,fn,got.views,got.collect,got.clear,
    List.isEmpty_nil,good.1.2,good.2.1,write,same,room,
    Bool.and_true,must,require,bind,Except.bind,pure,Except.pure,if_true]
  simp only [EchoReceive.put,got.retired,List.nil_append,returned,HostLive.Machine.put,room]
  rfl

def actual (p : Schema.Program) (g : Func) (w v : Start) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (s : Store) (code : Raw.Block)
    (b : Raw.Budget) (record : Raw.Full.Value) (sent : Nat) (z : IOState emptyObs) :=
  Valid p g b (stack v body inner s) ⟨Raw.start Raw.machine 5 code,[],0⟩ (start g w v b)
    (returned v s record sent z)

theorem nested (fn : p.fns[5]? = some g) (bodyAt : g.body = some code)
    (checked : function p g = true) (sig : EchoFrameCall.sendOK p g = true)
    (depth : 0 < b.depth) (room : v.data.host.calls.room = 1)
    (count : Counted p g w v j l base b fuel z s mid sent record)
    (ctrl : r.active.ctrl = Complete.entered v.ctrl body inner code)
    (mem : r.active.data.host = Complete.send w v g s)
    (shape : layout r = true) (within : r.active.ctrl.ticks ≤ 64) :
    ∃ a, execute p r = some a ∧ actual p g w v body inner s code b record sent z a := by
  letI := base
  obtain ⟨c,out,atStart,prep,run,done⟩ := senderReturn sig count.returned
  have began : Calls.Begins p 5 (Complete.args w) b g c
      (senderStore g 1 (buffer w) (Parser.length w)) := by
    refine ⟨depth,fn,atStart,?_,prep⟩
    rw [← Raw.initial Raw.machine,atStart]
    rfl
  have inv := StaticFlow.entered checked began v.data.host.calls.input
  simp only [Raw.beginAt,fn,bodyAt,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at atStart
  subst c
  let x := stack v body inner s
  let initial : Cursor := ⟨Raw.start Raw.machine 5 code,[],0⟩
  have control : r.active.ctrl = embed x initial := by
    rw [ctrl,embed,Parser.Offset.embed]
    simp [initial,x,stack,Complete.entered]
  have data : r.active.data.host = memory x (start g w v b) := by
    rw [mem]
    simp only [memory,start,Calls.boot,(senderSlots sig).1]
    rfl
  rw [control] at within
  simp only [execute,shape,guard,if_true,pure,fn,Option.bind_eq_bind,Option.bind_some,control,data]
  exact simulate (x := x) (m := start g w v b) inv rfl run (resumes fn room count done)
    within (Nat.lt_succ_self _)

#print axioms resumes
#print axioms nested

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
