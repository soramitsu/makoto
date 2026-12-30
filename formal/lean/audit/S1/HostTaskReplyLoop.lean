import HostTaskReplyPop

/-! Complete PC 64 at any clock with at least one remaining tick.
    Running the interpreter leaves the actual header and a matched
    receipt, including on replacement of an older receipt. -/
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

def endAt (l : Raw.Loop) (outer : Raw.Window) (d : Again.Increment) (y : Int) : Start :=
  ⟨top l outer (d.after.ticks+1),receipt d.here.data y,d.here.aux⟩

theorem copyPath (h : Prepared p f v x) (r : Requested p b v x d)
    (shape : Tail body l outer m) (pos : d = payment body l outer m v x)
    (dest : slots f = true) (ok : Raw.Data.inRange .U64 y = true)
    (paid : d.after.ticks+1 ≤ lim.steps) :
    runPathAt lim p f [64,0,0,32] (returnedWord d y) =
      some (endAt l outer d y) := by
  obtain ⟨did,typed,free,_⟩ := copy h r dest ok
  have ran := line (p := p) (a := (returnedWord d y).data) (z := receipt d.here.data y)
    (stmt := ⟨copyWord,64,m.count⟩) (body := failure m) (i := 3)
    (n := d.after.ticks) (b := lim) rfl ⟨rfl,rfl⟩ rfl paid did typed free rfl rfl
    f d.here.aux (cursor body l outer 17 d.after.ticks).live.stack [0,0,32]
  have ctrl : d.after = during body l outer m 3 d.after.ticks := by rw [pos];rfl
  have eq : returnedWord d y =
      ⟨during body l outer m 3 d.after.ticks,(returnedWord d y).data,d.here.aux⟩ :=
    congrArg (fun k => (⟨k,(returnedWord d y).data,d.here.aux⟩ : Start)) ctrl
  rw [eq]
  exact ran.trans (tail shape typed free d.here.aux f (d.after.ticks+1) lim)

theorem counted (h : Prepared p f v x) (r : Requested p b v x d)
    (shape : Tail body l outer m) (pos : d = payment body l outer m v x)
    (dest : slots f = true) (ok : Raw.Data.inRange .U64 y = true)
    (paid : d.after.ticks+1 ≤ lim.steps) :
    Again.ordinary lim p [64,0,0,32] (returnedWord d y) =
      some (endAt l outer d y) := by
  let w := returnedWord d y
  let t := endAt l outer d y
  have free : vacant w.data = true := by
    change vacant (put d.here.data 42 y) = true
    simpa [vacant,put,Machine.put,EchoCounter.put] using r.path.closed.clear
  have who : w.data.host.calls.live.fid = 10 := by
    change d.here.data.host.calls.live.fid = 10
    rw [r.data]
    exact h.who
  have fid : w.ctrl.live.fid = 10 := by
    change d.after.live.fid = 10
    rw [pos]
    rfl
  have idx := (Machine.checked h.call).1
  rw [h.who] at idx
  obtain ⟨_,_,clear,blank⟩ := copy h r dest ok
  have after : vacant t.data = true := clear
  have hole : (store t).locals[38]? = some Raw.Full.empty := blank
  unfold w t at *
  simp only [Again.ordinary,idx,free,fid,who,copyPath h r shape pos dest ok paid,after,hole,
    beq_self_eq_true,Bool.and_self,guard,ite_true,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some]

theorem resume (h : Prepared p f v x) (r : Requested p b v x d)
    (shape : Tail body l outer m) (pos : d = payment body l outer m v x)
    (clear : v.aux 37 = none) (dest : slots f = true) (ok : Raw.Data.inRange .U64 y = true)
    (paid : d.after.ticks+1 ≤ lim.steps) :
    countedAt p lim (returnedWord d y) = some (endAt l outer d y) := by
  let w := returnedWord d y
  let t := endAt l outer d y
  have free : Constructor.current w = none := by
    unfold w
    rw [pos]
    rfl
  have fid : w.ctrl.live.fid = 10 := by
    change d.after.live.fid = 10
    rw [pos]
    rfl
  have pc : Again.atPC w = 64 := r.next
  have head : Listener.header t = true := by
    simp [t,endAt,Listener.header,top,atStack,shape.loop,shape.endPC]
  have tick : t.ctrl.ticks = w.ctrl.ticks+1 := rfl
  have time : w.ctrl.ticks+1 ≤ lim.steps := paid
  unfold w t at *
  simp only [countedAt,fid,free,pc,readyToCount h r clear ok,counted h r shape pos dest ok paid,
    head,tick,decide_eq_true time,beq_self_eq_true,Bool.and_self,guard,ite_true,
    Option.isNone_none,Option.pure_def,Option.bind_eq_bind,Option.bind_some]

#print axioms copyPath
#print axioms counted
#print axioms resume
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
