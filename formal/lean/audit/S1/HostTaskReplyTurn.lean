import HostTaskReplyLoop

/-! Dispatch the continuation returned by firing the real atomic
    operation. For any old U64 word the caller rejoins the loop,
    with its counter receipt ready for a subsequent refusal. -/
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

theorem dispatch {w t : Start}
    (site : Raw.Full.place Raw.machine w.ctrl.live.stack = 64)
    (hit : countedAt p (time level minimum slice w) w = some t)
    (worker caller : Raw.Budget) (base : Mutex.Machine) (o : Heap.Oracle) :
    let d := OptionStep.route p level minimum slice worker base .resuming
    (Constructor.machine p caller o d).dispatch w = .next t := by
  intro d
  have clear : sharedCopy w = false := by
    cases copy : sharedCopy w with
    | false => rfl
    | true => have := OptionStep.copiedSite copy; omega
  rw [Listener.transparent (recorded hit).1]
  unfold d
  rw [OptionStep.route,OptionStep.aside (by omega) (by omega) clear]
  simp [OptionStep.returning,finishAt,repeatAt,restore,shutdown,Again.atPC,site,hit]

theorem repeated (r : Requested p b v x d) (ok : Raw.Data.inRange .U64 y = true)
    (l : Raw.Loop) (outer : Raw.Window) :
    let t := endAt l outer d y
    (store t).locals[42]? = some (EchoCounter.word y) ∧
    (store t).locals[43]? = some (EchoCounter.word y) ∧ Cycle.vacantWord t = true := by
  intro t
  obtain ⟨first,_,room⟩ := readWord r y
  obtain ⟨_,second,other⟩ := EchoCounter.installed room (EchoCounter.wordLive y)
  obtain ⟨auxA,auxB,clean,_⟩ := r.path.writable
  have a : (store t).locals[42]? = some (EchoCounter.word y) :=
    (other 42 (by decide)).trans first
  have z : (store t).locals[43]? = some (EchoCounter.word y) := second
  have none : (store t).tickets = [] := by
    change (EchoCounter.put (EchoCounter.put (store d.here) 42 (EchoCounter.word y))
      43 (EchoCounter.word y)).tickets = []
    simp [EchoCounter.put,clean]
  have left : t.aux 42 = Option.none := auxA
  have right : t.aux 43 = Option.none := auxB
  exact ⟨a,z,by simp [Cycle.vacantWord,left,right,none,a,z,EchoCounter.word,number,ok]⟩

structure Rejoined (p : Schema.Program) (b : Raw.Budget) (d : Again.Increment)
    (y : Int) (t : Start) : Prop where
  check : countedAt p b (returnedWord d y) = some t
  header : Listener.header t = true
  ticks : t.ctrl.ticks = d.after.ticks+1
  data : t.data = receipt d.here.data y
  slots : t.aux = d.here.aux
  word : (store t).locals[42]? = some (EchoCounter.word y)
  copy : (store t).locals[43]? = some (EchoCounter.word y)
  free : Cycle.vacantWord t = true

theorem rejoin (h : Prepared p f v x) (r : Requested p b v x d)
    (clear : v.aux 37 = none) (dest : slots f = true) (ok : Raw.Data.inRange .U64 y = true)
    (wide : 1 ≤ slice) (level minimum : Nat) (worker caller : Raw.Budget)
    (base : Mutex.Machine) (o : Heap.Oracle) :
    let dr := OptionStep.route p level minimum slice worker base .resuming
    let w := returnedWord d y
    ∃ t, (Constructor.machine p caller o dr).dispatch w = .next t ∧
      Rejoined p (time level minimum slice w) d y t := by
  intro dr w
  obtain ⟨body,l,outer,m,shape,pos⟩ := r.shape
  have paid : d.after.ticks+1 ≤ (time level minimum slice w).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  have hit := resume h r shape pos clear dest ok paid
  obtain ⟨first,second,free⟩ := repeated r ok l outer
  exact ⟨_,dispatch r.next hit worker caller base o,hit,(recorded hit).2.2.2.2.1,
    rfl,rfl,rfl,first,second,free⟩

#print axioms dispatch
#print axioms repeated
#print axioms rejoin
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
