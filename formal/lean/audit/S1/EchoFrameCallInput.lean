import EchoWorkerCode
import EchoReceiveCode
import EchoWritebackRun

/-! The live prefix selected by the worker's range check. The store may
    contain records from prior iterations and arbitrary unused slots. -/
namespace Makoto.S1.Raw.Full.Goal.EchoFrameCall
open Schema HostLive
open EchoReceive (Free put putOther Caller Trace copy)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
  {fd : Int} {xs : List Int} {u k i : Nat} {v : Full.Value} {obs : Machine.Obs}
  {rs : Machine.Tape obs} {w : Effects.World}

abbrev Clear := EchoWriteback.Slots

theorem Clear.write (h : Clear s) (i : Nat) (owner : v.owners = []) : Clear (put s i v) :=
  h.put i owner

theorem Clear.atSlot (h : Clear s) (le : i ≤ 32) (v : Full.Value) :
    (put s i v).locals[i]? = some v := EchoWriteback.atSlot h le v

theorem Clear.set (h : Clear s) (lt : i ≤ 32) (live : v.live = true) :
    Full.assign s ⟨i,[]⟩ v = some (put s i v) := EchoWriteback.write h lt live

theorem Clear.localStep {rv : Schema.Rvalue} (h : Clear s) (who : Caller p f m) (lt : i ≤ 32)
    (value : compute s rv = .ok (v,s)) (live : v.live = true) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Let i rv) =
      .ok {data := ⟨Machine.put m (put s i v),w,rs⟩} := by
  exact EchoReceive.ordinary who rfl (EchoWriteback.letStep f h lt value live)

def headOp : Schema.Rvalue := .Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize))
def headState (s : Store) (u : Nat) := put s 19 (bit (decide (0 < u)))
def checkOp : StmtKind := .RangeCheck ⟨4,[]⟩ (.Const (.Int "0" .Usize)) (.Copy 5) 20 21
def loan : Schema.Place := ⟨4,[.Range 20 21]⟩

def measured (s : Store) (u : Nat) :=
  let t := put (put s 20 (number 0 .Usize)) 21 (number u .Usize)
  {t with tickets := [Data.Ticket.mk 4 [] 20 4096 0, Data.Ticket.mk 4 [] 21 4096 u] ++ t.tickets}

theorem Clear.measured (h : Clear s) (u : Nat) : Clear (EchoFrameCall.measured s u) := by
  have t := (h.write 20 (EchoReceive.numberFree 0 .Usize)).write 21 (EchoReceive.numberFree u .Usize)
  exact ⟨⟨t.width,t.owners⟩,t.capacity⟩

theorem measureSame {l : Nat} (lo : l ≠ 20) (hi : l ≠ 21) :
    (measured s u).locals[l]? = s.locals[l]? := by
  simp [measured,put,Ne.symm lo,Ne.symm hi]

theorem beginHead (who : Caller p f m) (h : Clear s)
    (used : s.locals[5]? = some (number u .Usize)) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Let 19 headOp) =
      .ok {data := ⟨Machine.put m (headState s u),w,rs⟩} ∧
    readOperand (headState s u) (.Copy 19) = some (bit (decide (0 < u)),headState s u) := by
  have c : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
  have cmp : Full.binary .Gt (number u .Usize) (number 0 .Usize) = .ok (bit (decide (0 < u))) := by
    simp [Full.binary,Full.ordered,number,shifts,require,bind,Except.bind,pure,Except.pure]
  refine ⟨h.localStep who (by decide) ?_ (EchoReceive.bitLive ..),copy (h.atSlot (by decide : 19 ≤ 32) _)
    (EchoReceive.bitLive ..) (EchoReceive.bitFree ..)⟩
  rw [headOp,compute,copy used (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,c,cmp]
  rfl

theorem arrayRow (arr : s.locals[4]? = some (EchoParse.input xs)) :
    rowAt s ⟨4,[]⟩ = some ⟨EchoParse.input xs,[],.array,xs.map (fun x => number x .U8),0,xs.length⟩ := by
  simp [rowAt,Full.cut,locate,resolve,Full.get,arr,guard,EchoParse.input,Full.Value.kind,Full.Value.children,
    Full.Kind.row]

theorem live (xs : List Int) : (EchoParse.input xs).live = true := by
  simp [EchoParse.input,Full.Value.live,Full.Value.every,filled,EchoReceive.numberLive]

theorem whole (arr : s.locals[4]? = some (EchoParse.input xs)) :
    Full.view s ⟨4,[]⟩ true = some (EchoParse.input xs) := by
  have eq : (xs.map fun x => number x .U8).take xs.length = xs.map fun x => number x .U8 :=
    List.take_of_length_le (by simp)
  simp [Full.view,Full.partly,arrayRow arr,Row.value,eq,show Full.Value.node .array
    (xs.map fun x => number x .U8) = EchoParse.input xs from rfl,live,guard]

theorem checkedView (h : Clear s) (arr : s.locals[4]? = some (EchoParse.input xs))
    (ready : EchoBuffer.Ready xs u) :
    Full.view (measured s u) loan true = some (EchoParse.input (xs.take u)) := by
  have lo : (measured s u).locals[20]? = some (number 0 .Usize) := by
    simpa [measured,put] using h.atSlot (by decide : 20 ≤ 32) (number 0 .Usize)
  have hi : (measured s u).locals[21]? = some (number u .Usize) :=
    (h.write 20 (EchoReceive.numberFree 0 .Usize)).atSlot (by decide : 21 ≤ 32) _
  have row : rowAt (measured s u) loan = some
      ⟨EchoParse.input xs,[],.array,xs.map (fun x => number x .U8),0,u⟩ := by
    have same : (measured s u).locals[4]? = some (EchoParse.input xs) :=
      (measureSame (by decide) (by decide)).trans arr
    simp [rowAt,loan,Full.cut,locate,resolve,Full.get,same,Full.Value.kind,Full.Value.children,
      Full.Kind.row,Store.nat,lo,hi,number,guard,EchoParse.input,ready.sized]
    simp [measured,ready.fits]
  simp [Full.view,Full.partly,row,Row.value,← List.map_take,
    show Full.Value.node .array ((xs.take u).map fun x => number x .U8) = EchoParse.input (xs.take u)
      from rfl,live,guard]

theorem rangeStep (who : Caller p f m) (h : Clear s)
    (a : Full.checked f 20 = true) (b : Full.checked f 21 = true)
    (used : s.locals[5]? = some (number u .Usize))
    (arr : s.locals[4]? = some (EchoParse.input xs)) (ready : EchoBuffer.Ready xs u) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ checkOp =
      .ok {data := ⟨Machine.put m (measured s u),w,rs⟩} := by
  have c : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
  have ran : Full.perform f s checkOp = .ok {data := measured s u} := by
    have lo := h.set (by decide : 20 ≤ 32) (EchoReceive.numberLive 0 .Usize)
    have hi := (h.write 20 (EchoReceive.numberFree 0 .Usize)).set (by decide : 21 ≤ 32) (EchoReceive.numberLive u .Usize)
    simp only [number] at lo hi
    have bound : (u : Int) ≤ 4096 := by have := ready.fits; omega
    simp only [checkOp,Full.perform,Full.measure,a,b,c,copy used (EchoReceive.numberLive ..) (EchoReceive.numberFree ..),
      arrayRow arr,ready.sized,lo,hi,require,bind,Except.bind,must,pure,Except.pure,number]
    simp [Full.records,Full.cut,bound,ready.sized,measured,number]
  simp only [checkOp] at ran ⊢
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,Calls.perform,
    who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside,ran]
  simp [require,Machine.ordinary,pure,Except.pure]

end Makoto.S1.Raw.Full.Goal.EchoFrameCall
