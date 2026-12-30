import HostMixedShutdownGuardsObserve
import HostMixedShutdownBudgetEntry

/-! Recover the guard answer by evaluating the same copied
    operand in the actual worker memory and branch interpreter. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {value : Option Raw.Full.Value}

theorem branch {yes : Bool} (slot : m.calls.live.store.locals[i]? = some (bit yes)) :
    Continuous.eng.branch m (.Copy i) = .ok ⟨m,{condition := yes},none⟩ := by
  have test : Full.branch m.calls.live.store (.Copy i) =
      .ok {data := m.calls.live.store,advice := {condition := yes}} := by
    rw [Full.branch,EchoReceive.copy slot
      (EchoReceive.bitLive _) (EchoReceive.bitFree _)]
    rfl
  simp only [Continuous.eng,HostLive.Machine.engine,Calls.branch,Calls.moved,
    List.all_nil,require,ite_true,bind,Except.bind,test]
  rfl

theorem agrees (hit : effectAt machine Continuous.eng p f m c.live.stack =
    .ok ⟨u,a,value⟩) : Agrees (erase machine c) m.calls.live.store a := by
  intro l fresh tail top x checked
  obtain ⟨flag,cond,slot,_⟩ := readBack checked
  cases stack : c.live.stack with
  | nil => simp [erase,eraseFrame,stack] at top
  | cons first rest =>
    cases first with
    | block => simp [erase,eraseFrame,eraseCont,stack] at top
    | loop loop phase entered =>
      simp only [erase,eraseFrame,stack,List.map_cons,eraseCont,List.cons.injEq,
        Cont.loop.injEq] at top
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := top
      rw [stack,effectAt,cond,branch slot] at hit
      cases hit
      rfl

theorem sampled (bound : Bound s t)
    (hit : effectAt machine Continuous.eng p f m c.live.stack = .ok ⟨u,a,value⟩)
    (check : s.check p (erase machine c) m.calls.live.store a = some r) :
    Within t (erase machine c) a ∧
      Bound r (t.after p (erase machine c) a) :=
  observed bound (agrees hit) check

#print axioms branch
#print axioms agrees
#print axioms sampled
end Makoto.S1.Raw.EchoBudget.Guards
