import HostTaskPositiveAwake

/-! Cooperative scheduling of the checked park. A blocked parent has
    no runnable continuation until a notification or cancellation.
    A permit posted before parking instead returns immediately. -/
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

abbrev Meta := Cooperative.Meta Raw.Full.Value
abbrev status := EchoWake.statusOf codes
variable {c : Ctrl} {value : Raw.Full.Value} {m : Meta} {now : Nat}

def sleep (p : Schema.Program) (b : Raw.Budget) (u : Start) (now : Nat)
    (m : Meta) : Option (Meta × Option Start) := do
  guard (m.id == 1 && decide (m.wait = .ready) && m.wake.isNone && m.result.isNone)
  let _ ← park p b u
  let (s,v) := Cooperative.park codes now Cooperative.never m
  match v with
  | none => return (s,none)
  | some x => return (s,some (← awake p b u x))

def wake (p : Schema.Program) (b : Raw.Budget) (u : Start) (m : Meta) :
    Option (Meta × Start) := do
  guard (m.id == 1 && decide (m.wait = .ready) && m.result.isNone)
  let x ← m.wake
  let g ← awake p b u x
  return ({m with wake := none},g)

theorem sleeps (run : park p b u = some c) (now : Nat) :
    sleep p b u now (status (.park false)) = some (status .waiting,none) ∧
    wake p b u (status .waiting) = none := by
  simp only [sleep,run,Option.bind_eq_bind,Option.bind_some,status,
    (EchoWake.sleeping codes now).1]
  exact ⟨rfl,rfl⟩

theorem early (run : park p b u = some c) (now : Nat)
    (ok : awake p b u codes.ok = some g) :
    sleep p b u now (Cooperative.unpark codes (status (.park false))) =
      some (status (.load false),some g) := by
  rw [(EchoWake.advertised codes (.park false) 0).1]
  simp only [sleep,run,Option.bind_eq_bind,Option.bind_some,EchoWake.post,
    (EchoWake.sleeping codes now).2,ok]
  rfl

theorem delivered (ok : awake p b u codes.ok = some g) (credit : Bool) :
    wake p b u (status (.woken credit)) = some (status (.load credit),g) ∧
    wake p b u (status (.load credit)) = none := by
  constructor
  · change wake p b u (status (.woken credit)) = _
    simp [wake,status,EchoWake.statusOf,ok,guard,Tasks.mainId]
  · rfl

theorem signalled (ok : awake p b u codes.ok = some g) :
    wake p b u (Cooperative.unpark codes (status .waiting)) =
        some (status (.load false),g) ∧
    wake p b u (Cooperative.unpark codes (Cooperative.unpark codes (status .waiting))) =
        some (status (.load true),g) :=
  ⟨(delivered ok false).1,(delivered ok true).1⟩

theorem cancelled (ok : awake p b u codes.cancelled = some g) :
    wake p b u (Cooperative.cancel codes (status .waiting)) =
      some ({status (.load false) with cancelled := true},g) := by
  simp [wake,Cooperative.cancel,Cooperative.Meta.woken,status,EchoWake.statusOf,
    ok,guard,Tasks.mainId]

theorem woke {v : Meta} (ok : wake p b u m = some (v,g)) :
    ∃ x, m.wake = some x ∧ v = {m with wake := none} ∧
      Retried p b u x g ∧ wake p b u v = none := by
  simp only [wake,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,x,got,_,run,rfl,rfl⟩ := ok
  exact ⟨x,got,rfl,retried run,by simp [wake]⟩

theorem asleep {v : Meta} (ok : sleep p b u now m = some (v,none)) :
    ∃ c, Switched p b u c ∧ m.cancelled = false ∧ m.permit = false ∧
      v = {m with wait := .park none} := by
  simp only [sleep,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,c,ran,ok⟩ := ok
  cases hc : m.cancelled <;> cases hp : m.permit <;>
    simp [Cooperative.park,hc,hp,Option.bind_eq_some_iff] at ok
  refine ⟨c,switched ran,rfl,rfl,?_⟩
  simpa [hc,hp] using ok.symm

theorem immediate {v : Meta} (ok : sleep p b u now m = some (v,some g)) :
    (m.cancelled = true ∧ v = m ∧ Retried p b u codes.cancelled g) ∨
    (m.cancelled = false ∧ m.permit = true ∧ v = {m with permit := false} ∧
      Retried p b u codes.ok g) := by
  simp only [sleep,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  cases hc : m.cancelled
  · cases hp : m.permit <;> simp [Cooperative.park,hc,hp,Option.bind_eq_some_iff] at ok
    obtain ⟨hs,hv⟩ := ok
    exact .inr ⟨rfl,rfl,by simpa [hc,hp] using hv.symm,retried hs⟩
  · simp [Cooperative.park,hc,Option.bind_eq_some_iff] at ok
    obtain ⟨hs,hv⟩ := ok
    exact .inl ⟨rfl,hv.symm,retried hs⟩

#print axioms immediate
#print axioms sleeps
#print axioms early
#print axioms delivered
#print axioms signalled
#print axioms cancelled
#print axioms woke
#print axioms asleep

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
