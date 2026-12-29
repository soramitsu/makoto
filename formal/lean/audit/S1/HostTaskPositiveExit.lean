import HostTaskPositiveFinish

/-! A completed parent can retire its own two handles and return
    without another switch. The main task's return ends the execution
    regardless of the completion state of detached workers. -/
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

variable {c : Ctrl} {s : S1.Frame} {act : Mutex.Act}

def next (p : Schema.Program) (b : Raw.Budget) (c : Ctrl) :=
  (Raw.step Raw.machine p b {} c).state

structure Ended (p : Schema.Program) (b : Raw.Budget) (u : Start) (c : Ctrl) (s : S1.Frame) :
    Prop where
  choice : ∃ a, Selected u true a
  counter : dropping (next p b u.ctrl) 74 17 = true
  mutex : dropping (next p b (next p b u.ctrl)) 75 12 = true
  release : ∃ f, p.fns[10]? = some f ∧ dropBoth f u.aux = some s
  last : ∃ w loc more, (next p b (next p b (next p b u.ctrl))).live.stack = [.block w] ∧
    Raw.machine.fetch w = some (⟨.Return (some (.Const (.Int "0" .U8))),76,loc⟩,more)
  run : Raw.run Raw.machine p b u.ctrl [{},{},{},{}] = (.returned,c)
  time : c.ticks = u.ctrl.ticks+4
  answer : ∃ v advice, Machine.perform p u.data.host
      (.Return (some (.Const (.Int "0" .U8)))) =
      .ok ⟨v,advice,some (number 0 .U8)⟩ ∧ Calls.finish p v.calls (number 0 .U8) = true

theorem ended (ok : endAt p b u = some (c,s)) : Ended p b u c s := by
  simp only [endAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists] at ok
  obtain ⟨_,⟨a,seen⟩,f,fn,_,⟨one,atomic⟩,_,⟨two,mutex⟩,_,drops,_,
    ⟨⟨three,ret⟩,answer⟩,_,⟨done,time⟩,rfl,rfl⟩ := ok
  refine ⟨⟨a,selected seen⟩,atomic,mutex,⟨f,fn,drops⟩,?_,?_,time,?_⟩
  · unfold returning at ret
    split at ret <;> try contradiction
    rename_i w stack
    split at ret <;> try contradiction
    exact ⟨w,_,_,stack,by assumption⟩
  · simp only [Raw.run,one,two,three,done,Raw.continuing,if_true,Bool.false_eq_true,if_false]
  · unfold answered at answer
    split at answer <;> try contradiction
    rename_i v a result event
    simp only [Bool.and_eq_true,beq_iff_eq] at answer
    obtain ⟨rfl,ok⟩ := answer
    exact ⟨v,a,event,ok⟩

theorem Ended.cleared (h : Ended p b u c s) (frame : u.aux = fixed) : s = fun _ => none := by
  obtain ⟨f,_,ok⟩ := h.release
  obtain ⟨_,_,_,_,atom,mutex,keep⟩ := released ok
  funext i
  by_cases a : i = 17
  · subst i; exact atom
  by_cases m : i = 12
  · subst i; exact mutex
  rw [keep i a m,frame]
  simp [fixed,EchoShared.install,setSlot,a,m,Mutex.prior]

theorem finished (ok : finish p b u = some act) :
    (∃ c s, Ended p b u c s) ∧ act = .ret (number 0 .U8) := by
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨c,s⟩,run,rfl⟩ := ok
  exact ⟨⟨c,s,ended run⟩,rfl⟩

theorem terminal (ok : finish p b u = some act) (m : Mutex.Machine)
    (r : Mutex.Table) (out : Choices.State) :
    Tasks.Fire m r 1 10 act out ↔ out = .exit (number 0 .U8) := by
  rw [(finished ok).2]
  constructor
  · intro fire
    cases fire with
    | exit => rfl
    | finish ne => exact False.elim (ne rfl)
  · rintro rfl
    exact .exit rfl

#print axioms ended
#print axioms Ended.cleared
#print axioms finished
#print axioms terminal

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
