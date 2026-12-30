import HostTaskReplyRefusal

/-! The scheduler writes the old word to local 42. The caller then
    saves it to 43. A reused receipt is writable on both assignments. -/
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

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}
variable {y : Int} {d : Again.Increment} {lim : Raw.Budget}

def wordSlot (f : Func) (i : Nat) := f.locals[i]?.any fun d => decide (d.ty = .Int .U64)

def slots (f : Func) := wordSlot f 42 && wordSlot f 43

def put (a : Mem) (i : Nat) (y : Int) : Mem :=
  let out := EchoCounter.put a.host.calls.live.store i (EchoCounter.word y)
  {a with host := {a.host with calls := Machine.put a.host.calls out}}

def receipt (a : Mem) (y : Int) := put (put a 42 y) 43 y

theorem hasType (h : wordSlot f i = true) (ok : Raw.Data.inRange .U64 y = true)
    (shape : Raw.Full.typed p f s = true) :
    Raw.Full.typed p f (EchoCounter.put s i (EchoCounter.word y)) = true := by
  simp only [Raw.Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape ⊢
  refine ⟨by simp [EchoCounter.put,shape.1],fun j v d here loc => ?_⟩
  by_cases eq : i = j
  · subst j
    have ty : d.ty = .Int .U64 := by simpa [wordSlot,loc] using h
    have width : i < s.locals.length := by
      rw [shape.1]
      exact (List.getElem?_eq_some_iff.mp loc).1
    simp [EchoCounter.put,width] at here
    rw [ty,← here]
    exact Static.hasFits (by rfl) (Static.widen (.number ok))
  · simp [EchoCounter.put,eq] at here
    exact shape.2 j v d here loc

theorem storeWord (idx : p.fns[a.host.calls.live.fid]? = some f)
    (h : wordSlot f i = true) (ok : Raw.Data.inRange .U64 y = true)
    (shape : Calls.shape p a.host.calls = true) :
    Calls.shape p (put a i y).host.calls = true := by
  simp only [put,Calls.shape,Calls.State.acts,Machine.put,List.all_cons,idx,
    Bool.and_eq_true] at shape ⊢
  exact ⟨hasType h ok shape.1,shape.2⟩

def copyWord : StmtKind := .Let 43 (.Use (.Copy 42))

theorem copyEffect (idx : p.fns[a.host.calls.live.fid]? = some f)
    (views : a.host.calls.live.views = [])
    (read : a.host.calls.live.store.locals[42]? = some (EchoCounter.word y))
    (room : EchoCounter.writable a.host.calls.live.store 43) :
    Machine.perform p a.host copyWord = .ok {data := (put a 43 y).host} := by
  have safe : ((Calls.touched (.Let 43 (.Use (.Copy 42)))).all
      (fun l => !a.host.calls.live.views.contains l)) = true := by rw [views];rfl
  have copied := EchoCounter.copied read (EchoCounter.wordLive y) (EchoCounter.wordFree y)
  have assigned := (EchoCounter.installed room (EchoCounter.wordLive y)).1
  simp only [Machine.perform,Machine.marked,Machine.ordinary,Calls.perform,idx,safe,
    copyWord,Calls.inside,Raw.Full.perform,Raw.Full.compute,copied,must,require,bind,
    Except.bind,pure,Except.pure,assigned]
  rfl

#print axioms hasType
#print axioms storeWord
#print axioms copyEffect
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
