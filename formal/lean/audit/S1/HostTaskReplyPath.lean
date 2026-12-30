import HostTaskReplyLine

/-! Run the actual close and status assignment through the ordinary
    interpreter at the current clock. Neither write disturbs the
    counter receipt or the ordinary holes for the shared handles. -/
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

theorem untouched (h : Prepared p f v x) :
    vacant (closed v.data x) = true ∧ vacant (saved v.data x) = true ∧
    (saved v.data x).host.calls.live.store.locals[38]? = some Raw.Full.empty ∧
    Cycle.vacantWord {v with data := saved v.data x} = true := by
  have clear := h.vacant
  have blank := h.blank
  have free := h.free
  simp only [Cycle.vacantWord,vacant,store,saved,closed,update,Machine.put,HostLive.write] at *
  simp at clear free ⊢
  exact ⟨clear,blank,free⟩

def during (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks)
    (i n : Nat) := arm body l outer 17 n (failure m) i

def afterClose (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks)
    (v : Start) (x : Int) : Start :=
  ⟨during body l outer m 2 (v.ctrl.ticks+2),saved v.data x,v.aux⟩

theorem path (h : Prepared p f v x) (pos : v.ctrl = pending body l outer m n)
    (paid : n+2 ≤ b.steps) :
    runPathAt b p f [61,62] v = some (afterClose body l outer m v x) := by
  obtain ⟨did,typed,wrote,shape,g,idx,leaf⟩ := effects h
  obtain ⟨clear,keep,_⟩ := untouched h
  have flat : Raw.plan p {} ⟨close,61,m.close⟩ = .next := by
    simp only [close,Raw.plan,Raw.invoke,idx,leaf]
    rfl
  let rest := (cursor body l outer 17 n).live.stack
  have one := line (body := failure m) (stmt := ⟨close,61,m.close⟩)
    (i := 0) (n := n) (b := b) (a := v.data) (z := closed v.data x)
    rfl (plain h.call) flat (by omega) did typed clear rfl rfl f v.aux rest [62]
  have two := line (body := failure m) (stmt := ⟨save,62,m.store⟩)
    (i := 1) (n := n+1) (b := b) (a := closed v.data x) (z := saved v.data x)
    rfl ⟨rfl,rfl⟩ (p := p) rfl paid wrote shape keep rfl rfl f v.aux rest []
  have start : v = ⟨window (failure m) 0 rest n,v.data,v.aux⟩ :=
    (show v = ⟨v.ctrl,v.data,v.aux⟩ from rfl).trans (by rw [pos];rfl)
  rw [start]
  exact one.trans (two.trans rfl)

theorem ordinary (h : Prepared p f v x) (pos : v.ctrl = pending body l outer m n)
    (paid : n+2 ≤ b.steps) :
    Again.ordinary b p [61,62] v = some (afterClose body l outer m v x) := by
  obtain ⟨_,clear,blank,_⟩ := untouched h
  have idx := (Machine.checked h.call).1
  rw [h.who] at idx
  have fid : v.ctrl.live.fid = 10 := by rw [pos];rfl
  have free : vacant (afterClose body l outer m v x).data = true := clear
  have hole : (store (afterClose body l outer m v x)).locals[38]? = some Raw.Full.empty := blank
  simp only [Again.ordinary,idx,h.vacant,fid,h.who,path h pos paid,free,hole,
    beq_self_eq_true,Bool.and_self,guard,ite_true,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some]

#print axioms untouched
#print axioms path
#print axioms ordinary
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
