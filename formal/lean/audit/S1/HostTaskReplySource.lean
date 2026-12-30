import HostTaskReplyPrefix

/-! Inspect the actual two switches following a launch, keeping
    every span for reconstruction of the executed control window.
    The send operation alone checks only through the spawn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

structure Marks where
  convert : Span
  value : Span
  error : Span
  failed : Span
  result : Span
  detach : Span
  close : Span
  store : Span
  add : Span
  count : Span

def grant (m : Marks) : Raw.Block := [⟨.Let 37 (.Variant 4 0 [.Move 36]),56,m.value⟩]

def refuse (m : Marks) : Raw.Block :=
  [⟨.Let 38 (.Struct 3 []),57,m.error⟩,⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,m.failed⟩]

def detach (m : Marks) : Raw.Block :=
  [⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,m.detach⟩]

def failure (m : Marks) : Raw.Block :=
  [⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,m.close⟩,
   ⟨.Let 41 (.Use (.Copy 40)),62,m.store⟩,
   ⟨.Call (some 42) (.Fn 21) [.Shared ⟨17,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],63,m.add⟩,
   ⟨.Let 43 (.Use (.Copy 42)),64,m.count⟩]

def convert (m : Marks) : Stmt :=
  ⟨.Switch (.Move 35) [⟨.Bind 1 [some 36],grant m⟩,⟨.None,refuse m⟩],55,m.convert⟩

def result (m : Marks) : Stmt :=
  ⟨.Switch (.Move 37) [⟨.Bind 0 [some 39],detach m⟩,⟨.Bind 1 [none],failure m⟩],59,m.result⟩

def decode (body : Raw.Block) : Option Marks :=
  match (body[15]? : Option Stmt),(body[16]? : Option Stmt),body[17]? with
  | some ⟨.Switch (.Move 35)
      [⟨.Bind 1 [some 36],[⟨.Let 37 (.Variant 4 0 [.Move 36]),56,b⟩]⟩,
       ⟨.None,[⟨.Let 38 (.Struct 3 []),57,c⟩,⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,d⟩]⟩],55,a⟩,
    some ⟨.Switch (.Move 37)
      [⟨.Bind 0 [some 39],[⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,f⟩]⟩,
       ⟨.Bind 1 [none],[⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,g⟩,
         ⟨.Let 41 (.Use (.Copy 40)),62,h⟩,
         ⟨.Call (some 42) (.Fn 21) [.Shared ⟨17,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],63,i⟩,
         ⟨.Let 43 (.Use (.Copy 42)),64,j⟩]⟩],59,e⟩,none =>
      some ⟨a,b,c,d,e,f,g,h,i,j⟩
  | _,_,_ => none

structure Tail (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks) : Prop where
  first : body[15]? = some (convert m)
  second : body[16]? = some (result m)
  done : body[17]? = none
  loop : l.site = 32
  endPC : outer.pc = 22

variable {m : Marks}

theorem decoded (read : decode body = some m) (site : l.site = 32)
    (endPC : outer.pc = 22) : Tail body l outer m := by
  unfold decode at read
  split at read <;> try contradiction
  cases read
  exact ⟨by assumption,by assumption,by assumption,site,endPC⟩

def source (q : Start) :=
  match q.ctrl.live.stack with
  | .block w :: _ => (decode w.body).isSome
  | _ => false

def checked (p : Schema.Program) := EchoDetach.check p && EchoShared.launch.all (linear p)

theorem ready (ok : checked p = true) : ∃ f, p.fns[36]? = some f ∧ f.body = none := by
  have decl := (Bool.and_eq_true_iff.mp ok).1
  simp only [EchoDetach.check,Bool.and_eq_true,Option.any_eq_true] at decl
  obtain ⟨f,slot,detach⟩ := decl.1.1.2
  refine ⟨f,slot,?_⟩
  unfold EchoDetach.declaration at detach
  split at detach <;> try contradiction
  assumption

#print axioms decoded
#print axioms ready
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
