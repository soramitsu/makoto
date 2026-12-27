import EchoWorkerService
import HostPortTotal

/-! Ordinary data steps of the parent. Shared cell identities live in
    the separate shared frame, outside the integer and byte store. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

structure Caller (p : Schema.Program) (f : Func) (m : Calls.State) : Prop where
  fn : p.fns[10]? = some f
  active : m.live.fid = 10
  views : m.live.views = []

structure Clean (s : Store) : Prop extends EchoReceive.Free s where
  inside : 30 < s.locals.length
  tickets : s.tickets = []

theorem Clean.write (h : Clean s) (i : Nat) (free : v.owners = []) : Clean (put s i v) :=
  ⟨h.toFree.put i free,by simpa [put] using h.inside,by simp [put,h.tickets]⟩

theorem Clean.atSlot (h : Clean s) (le : i ≤ 30) (v : Full.Value) :
    (put s i v).locals[i]? = some v := by
  have := h.inside
  simp [put,show i < s.locals.length by omega]

theorem Clean.set (h : Clean s) (lt : i ≤ 30) (live : v.live = true) :
    Full.assign s ⟨i,[]⟩ v = some (put s i v) := by
  have bound : i < s.locals.length := Nat.lt_of_le_of_lt lt h.inside
  have old := h.owners i s.locals[i] (List.getElem?_eq_getElem bound)
  simp [Full.assign,locate,resolve,Full.get,Full.patch,live,old,Store.replace,put,guard,bound]

abbrev action (m : Calls.State) (s : Store) (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.Memory obs := ⟨Machine.put m s,w,rs⟩

theorem bindStep {rv : Schema.Rvalue} (who : Caller p f m)
    (h : Clean s) (lt : i ≤ 30) (eval : compute s rv = .ok (v,s)) (live : v.live = true) :
    Machine.perform p (action m s w rs) (.Let i rv) = .ok {data := action m (put s i v) w rs} := by
  have ran : Full.perform f s (.Let i rv) = .ok {data := put s i v} := by
    rw [Full.perform,eval]
    change (do return {data := ← must (Full.assign s ⟨i,[]⟩ v)} : X Change) = _
    rw [h.set lt live]
    rfl
  simp only [action,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,Calls.perform,
    who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside,ran]
  simp [require,Machine.ordinary,pure,Except.pure]

theorem useStep (who : Caller p f m) (h : Clean s) (lt : i ≤ 30)
    (here : s.locals[j]? = some v) (live : v.live = true) :
    Machine.perform p (action m s w rs) (.Let i (.Use (.Copy j))) =
      .ok {data := action m (put s i v) w rs} := by
  refine bindStep who h lt ?_ live
  rw [compute,copy here live (h.owners _ _ here)]
  rfl

theorem branchStep {b : Bool} (who : Caller p f m) (here : s.locals[i]? = some (bit b))
    (yes no : Block) :
    Machine.perform p (action m s w rs) (.If (.Copy i) yes no) =
      .ok {data := action m s w rs,advice := {condition := b}} := by
  have ran : Full.perform f s (.If (.Copy i) yes no) = .ok {data := s,advice := {condition := b}} := by
    rw [Full.perform,Full.branch,copy here (bitLive _) (EchoReceive.bitFree _)]
    rfl
  simp only [action,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,Calls.perform,
    who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside,ran]
  simp [require,Machine.ordinary,pure,Except.pure]

def testZero (op : BinOp) : Schema.Rvalue :=
  .Binary op (.Copy 3) (.Const (.Int "0" .U64))
def negative (i : Nat) : Schema.Rvalue :=
  .Binary .Lt (.Copy i) (.Const (.Int "0" .I64))

theorem zeroTest (h : s.locals[3]? = some (number x .U64)) (eq : Bool) :
    compute s (testZero (if eq then .Eq else .Ne)) =
      .ok (bit (if eq then decide (x = 0) else decide (x ≠ 0)),s) := by
  have c : readOperand s (.Const (.Int "0" .U64)) = some (number 0 .U64,s) := by cbv
  rw [testZero,compute,copy h (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,c]
  cases eq <;> simp [Full.binary,number,Full.kin,Full.Value.kind,Full.Value.owners,
    Full.Kind.owns,Full.same,Full.sameAll,require,bind,Except.bind,pure,Except.pure]

theorem negativeTest (h : s.locals[i]? = some (number x .I64)) :
    compute s (negative i) = .ok (bit (decide (x < 0)),s) := by
  have c : readOperand s (.Const (.Int "0" .I64)) = some (number 0 .I64,s) := by cbv
  rw [negative,compute,copy h (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,c]
  simp [Full.binary,number,Full.ordered,shifts,require,bind,Except.bind,pure,Except.pure]

theorem geTest (limit : s.locals[3]? = some (number x .U64))
    (counter : s.locals[22]? = some (number y .U64)) :
    compute s (.Binary .Ge (.Copy 22) (.Copy 3)) = .ok (bit (decide (x ≤ y)),s) := by
  rw [compute,copy counter (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,copy limit (numberLive ..) (EchoReceive.numberFree ..)]
  simp [Full.binary,number,Full.ordered,shifts,require,bind,Except.bind,pure,Except.pure,ge_iff_le]

theorem skip (who : Caller p f m) (again : Bool) :
    Machine.perform p (action m s w rs) (if again then .Continue 0 else .Break 0) =
      .ok {data := action m s w rs} := by
  cases again <;> simp [action,Machine.perform,Machine.marked,Machine.put,Calls.perform,who.active,
    who.fn,must,bind,Except.bind,who.views,Calls.inside,Full.perform,require,Machine.ordinary,
    pure,Except.pure]

end Makoto.S1.HostLive.StaticFlow.EchoParent
