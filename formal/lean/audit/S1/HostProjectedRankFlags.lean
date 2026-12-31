import HostProjectedRankSize

/-! A suppressed branch is impossible in the real data interpreter.
    Only a constant false or a copy from a proved false slot can make
    the control checker omit the positive arm. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

def simple (m : HostBox.Memory obs) (x : Full.X Calls.Change) :=
  HostBox.ordinary m (Machine.ordinary m.host x)

theorem source {x : Full.X Calls.Change} (ok : simple m x = .ok d) :
    ∃ z, x = .ok z ∧ d.advice = z.advice ∧ d.data.host.calls = z.data := by
  cases x with
  | error => contradiction
  | ok z => cases ok; exact ⟨z,rfl,rfl,rfl⟩

theorem copied {v : Full.Value} (ok : readOperand s (.Copy i) = some (v,t)) :
    t = s ∧ s.locals[i]? = some v := by
  simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,_,rfl,rfl⟩ := ok
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  exact ⟨rfl,(Goal.loadSlot read).1⟩

theorem truth {b : Bool} (held : Holds s hint)
    (read : readOperand s o = some (bit b,t)) (yes : b = true) :
    demand hint o = true := by
  cases o with
  | Move => rfl
  | Copy i =>
    have value := (copied read).2
    by_cases mark : hint = some i
    · rw [held _ mark] at value
      cases yes
      contradiction
    simp [demand,mark]
  | Const c =>
    cases c <;> try rfl
    rename_i value
    cases value <;> try rfl
    cases yes
    simp [readOperand,constant,bit] at read

theorem readTest {e : Full.Change} (held : Holds s hint)
    (ok : Full.branch s o = .ok e) :
    ∃ b, e.advice = {condition := b} ∧ (b = true → demand hint o = true) := by
  simp only [Full.branch,bindOk,mustOk,Prod.exists] at ok
  obtain ⟨v,t,read,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i b t eq
  cases eq
  cases ok
  exact ⟨b,rfl,truth held read⟩

theorem branch {yes no : Block} (held : Holds m.host.calls.live.store hint)
    (ok : perform oracle p m (.If o yes no) = .ok d) :
    ∃ b, d.advice = {condition := b} ∧ (b = true → demand hint o = true) := by
  obtain ⟨_,ran,adv,_⟩ := source (m := m)
    (x := Calls.perform p m.host.calls (.If o yes no)) ok
  simp only [Calls.perform,Calls.inside,Full.perform,bindOk,mustOk,reqOk,pureOk] at ran
  obtain ⟨_,_,_,_,_,hit,rfl⟩ := ran
  obtain ⟨b,eq,known⟩ := readTest held hit
  exact ⟨b,adv.trans eq,known⟩

theorem loopTest (held : Holds m.host.calls.live.store hint)
    (ok : (engine obs oracle).branch m o = .ok d) :
    ∃ b, d.advice = {condition := b} ∧ (b = true → demand hint o = true) := by
  obtain ⟨_,ran,adv,_⟩ := source (m := m) (x := Calls.branch m.host.calls o) ok
  simp only [Calls.branch,bindOk,reqOk,pureOk] at ran
  obtain ⟨_,_,_,hit,rfl⟩ := ran
  obtain ⟨b,eq,known⟩ := readTest held hit
  exact ⟨b,adv.trans eq,known⟩

#print axioms source
#print axioms copied
#print axioms truth
#print axioms readTest
#print axioms branch
#print axioms loopTest
end Makoto.S1.HostReserve.Projected.Controls
