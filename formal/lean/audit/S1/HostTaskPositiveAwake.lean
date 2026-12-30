import HostTaskPositivePark

/-! Only an actual return of the no-deadline park supplies slot 48.
    Install that value once and run back to the poll with the same
    listener limit and accepted count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

variable {c : Ctrl} {value : Raw.Full.Value}

def codes : Cooperative.Codes Raw.Full.Value :=
  ⟨number 0 .I64,number (-125) .I64,number (-110) .I64⟩

def retrySites : List Nat := [73,0,67,67,0,67]

def deliver (u : Start) (c : Ctrl) (value : Raw.Full.Value) : Start :=
  Mutex.movedTo u c (EchoCounter.put (store u) 48 value)

def awake (p : Schema.Program) (b : Raw.Budget) (u : Start) (value : Raw.Full.Value) :
    Option Start := do
  guard (value == codes.ok || value == codes.cancelled)
  let c ← park p b u
  let a ← reached u
  let f ← p.fns[10]?
  let g ← steps b p f retrySites (deliver u c value)
  guard (active g && same g a && place Raw.machine g.ctrl.live.stack == 68 && pollSite g &&
    (store g).locals[48]? == some value && (store g).locals[49]? == some value &&
    (store g).locals[47]? == some (bit false) && g.ctrl.ticks == u.ctrl.ticks+3)
  return g

structure Retried (p : Schema.Program) (b : Raw.Budget) (u : Start) (value : Raw.Full.Value)
    (g : Start) : Prop where
  code : value = codes.ok ∨ value = codes.cancelled
  limit : ∃ a, Met u a ∧ same g a = true
  trace : ∃ f c, p.fns[10]? = some f ∧ Switched p b u c ∧
    Raw.Full.assign (store u) ⟨48,[]⟩ value = some (store (deliver u c value)) ∧
    runPathAt b p f retrySites (deliver u c value) = some g
  on : active g = true
  site : place Raw.machine g.ctrl.live.stack = 68 ∧ pollSite g = true
  flag : (store g).locals[47]? = some (bit false)
  result : (store g).locals[48]? = some value ∧ (store g).locals[49]? = some value
  time : g.ctrl.ticks = u.ctrl.ticks+3
  kept : Kept u g

theorem retried (ok : awake p b u value = some g) : Retried p b u value g := by
  simp only [awake,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨_,answer,c,call,a,limit,f,fn,_,path,_,
    ⟨⟨⟨⟨⟨⟨⟨on,held⟩,site⟩,poll⟩,saved⟩,copy⟩,flag⟩,time⟩,rfl⟩ := ok
  have h := switched call
  obtain ⟨ran,kept⟩ := walked path
  have live : value.live = true := by
    rcases answer with rfl|rfl <;> simp only [codes,EchoReceive.numberLive]
  have write := (EchoCounter.installed h.free.1 live).1
  refine ⟨answer,⟨a,met limit,held⟩,⟨f,c,fn,h,write,ran⟩,on,⟨site,poll⟩,flag,
    ⟨saved,copy⟩,time,?_⟩
  refine Kept.trans ?_ kept
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Retried.traced (h : Retried p b u value g) (frame : u.aux = fixed) (o : Heap.Oracle) :
    ∃ f c, p.fns[10]? = some f ∧ Switched p b u c ∧
      RouteAt b p f o retrySites (deliver u c value) g ∧ Separate g := by
  obtain ⟨f,c,fn,sw,_,path⟩ := h.trace
  obtain ⟨a,choice⟩ := sw.choice
  have free := separate frame (vacantOf choice.on)
  have sep : Separate (deliver u c value) := by
    intro i held
    have ne : i ≠ 48 := by
      rintro rfl
      change (u.aux 48).isSome = true at held
      rw [sw.free.2] at held
      contradiction
    have live : value.live = true := by
      rcases h.code with rfl|rfl <;> simp only [codes,EchoReceive.numberLive]
    exact ((EchoCounter.installed sw.free.1 live).2.2 i ne).trans (free i held)
  have ran := tracedAt (q := deliver u c value) frame sep path o
  exact ⟨f,c,fn,sw,ran,ran.result.2.1⟩

#print axioms retried
#print axioms Retried.traced

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
