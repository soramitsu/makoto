import HostTaskReplyEffects

/-! An ordinary host or scalar operation followed by straight-line
    control preserves the launch frame. Each such transition costs
    one tick of the supplied budget. -/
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
variable {stmt : Stmt} {rest : Raw.Spine Raw.Window} {z : Mem}

def window (body : Raw.Block) (i : Nat) (rest : Raw.Spine Raw.Window) (n : Nat) :=
  atStack (.block ⟨body,i⟩ :: rest) n

theorem linear (read : body[i]? = some stmt) (time : n < b.steps)
    (flat : Raw.plan p {} stmt = .next) (rest : Raw.Spine Raw.Window) :
    Raw.step Raw.machine p b {} (window body i rest n) =
      ⟨.next,.running,window body (i+1) rest (n+1)⟩ := by
  have fetch : Raw.machine.fetch ⟨body,i⟩ = some (stmt,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  rw [Static.fetched' (c := window body i rest n) (k := rest) rfl fetch time rfl,flat]
  rfl

theorem line (read : body[i]? = some stmt)
    (clean : HostReserve.marked p stmt.kind = false ∧ HostBox.marked p stmt.kind = false)
    (flat : Raw.plan p {} stmt = .next) (time : n < b.steps)
    (did : Machine.perform p a.host stmt.kind = .ok {data := z.host})
    (typed : Calls.shape p z.host.calls = true)
    (clear : vacant z = true) (cursor : z.next = a.next) (stock : z.stock = a.stock)
    (f : Func) (aux : S1.Frame) (rest : Raw.Spine Raw.Window) (xs : List Nat) :
    runPathAt b p f (stmt.site :: xs) ⟨window body i rest n,a,aux⟩ =
      runPathAt b p f xs ⟨window body (i+1) rest (n+1),z,aux⟩ := by
  let t := window body i rest n
  have fetch : Raw.machine.fetch ⟨body,i⟩ = some (stmt,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  have atSite : place Raw.machine t.live.stack = stmt.site := by
    simp [t,window,atStack,Raw.Full.place,fetch]
  have plain : Mutex.independent p t.live.stack = true := by
    simp [t,window,atStack,Mutex.independent,fetch,clean.1,clean.2]
  have room : spent Raw.machine b t = false := by
    simp [t,window,atStack,spent,fetch,Nat.not_le.mpr time]
  let run := Mutex.generic HostReserve.VC.Package.Echo.Parent.grant
  have act : effectAt Raw.machine run p f a t.live.stack = .ok {data := z} := by
    simp only [t,window,atStack,effectAt,fetch,run,HostReserve.engine,
      HostReserve.perform,clean.1,Bool.false_eq_true,if_false,HostBox.perform,clean.2,did,
      HostBox.ordinary]
    rw [← cursor,← stock]
  have shape : run.shape p f z = true := typed
  rw [runPathAt]
  unfold t run at *
  simp only [atSite,plain,room,act,shape,linear read time flat rest,clear,cursor,stock,
    beq_self_eq_true,Option.isNone_none,Bool.not_false,Bool.and_self,guard,ite_true,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]

#print axioms linear
#print axioms line
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
