import EchoReceiveRun

/-! Local data operations after send_all and on return from shift. -/
namespace Makoto.S1.Raw.Full.Goal.EchoWriteback
open Schema HostLive EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144

structure Slots (s : Store) : Prop extends Free s where
  capacity : 32 < s.locals.length

structure Access (f : Func) : Prop where
  total : Calls.writable f 17 = true
  stop : Calls.writable f 18 = true
  count : Calls.writable f 5 = true

def addition : Rvalue := .Binary .Add (.Copy 17) (.Copy 29)
def short : Rvalue := .Binary .Lt (.Copy 28) (.Copy 23)
def subtraction : Rvalue := .Binary .Sub (.Copy 5) (.Copy 23)

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s : Store} {v : Full.Value}
  {i l u k sent acc : Nat} {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs}

theorem Slots.put (h : Slots s) (i : Nat) (owner : v.owners = []) : Slots (EchoReceive.put s i v) :=
  ⟨h.toFree.put i owner,by simpa [EchoReceive.put] using h.capacity⟩

theorem atSlot (h : Slots s) (le : i ≤ 32) (v : Full.Value) :
    (put s i v).locals[i]? = some v := by
  have := h.capacity
  simp [put,show i < s.locals.length by omega]

theorem write (h : Slots s) (lt : i ≤ 32) (live : v.live = true) :
    Full.assign s ⟨i,[]⟩ v = some (put s i v) := by
  have inside := Nat.lt_of_le_of_lt lt h.capacity
  have old := h.owners i s.locals[i] (List.getElem?_eq_getElem inside)
  simp [Full.assign,locate,resolve,Full.get,Full.patch,live,old,Store.replace,put,guard,inside]

theorem letStep {rv : Rvalue} (f : Func) (h : Slots s) (lt : i ≤ 32)
    (value : compute s rv = .ok (v,s)) (live : v.live = true) :
    Full.perform f s (.Let i rv) = .ok {data := put s i v} := by
  rw [Full.perform,value]
  change (do return {data := ← must (Full.assign s ⟨i,[]⟩ v)} : X Change) = _
  rw [write h lt live]
  rfl

theorem assignStep {arg : Schema.Operand} (who : Caller p f m) (h : Slots s) (idx : i ≤ 32)
    (writable : Calls.writable f i = true) (read : readOperand s arg = some (v,s)) (live : v.live = true) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Assign ⟨i,[]⟩ arg) =
      .ok {data := ⟨Machine.put m (put s i v),w,rs⟩} := by
  simp [Machine.perform,Machine.marked,Machine.ordinary,Machine.put,Calls.perform,who.active,
    who.fn,must,bind,Except.bind,who.views,Calls.inside,Calls.write,require,writable,
    read,write h idx live,pure,Except.pure]

theorem copied (f : Func) (h : Slots s) (here : s.locals[27]? = some (number sent .Usize)) :
    Full.perform f s (.Let 28 (.Use (.Copy 27))) =
      .ok {data := put s 28 (number sent .Usize)} := by
  refine letStep f h (by decide) ?_ (numberLive ..)
  rw [compute,copy here (numberLive ..) (numberFree ..)]
  rfl

private theorem convert {z : Int} (f : Func) (h : Slots s) (here : s.locals[28]? = some (number z .Usize))
    (ok : Fits (Data.signed .U64) (Data.bits .U64) z) :
    Full.perform f s (.Let 29 (.Cast (.Copy 28) .U64 false)) =
      .ok {data := put s 29 (number z .U64)} := by
  refine letStep f h (by decide) ?_ (numberLive ..)
  rw [compute,copy here (numberLive ..) (numberFree ..)]
  simp [must,number,bind,Except.bind,Full.convert,Full.exact,ok,pure,Except.pure]

theorem widen (f : Func) (h : Slots s) (here : s.locals[28]? = some (number sent .Usize))
    (small : sent ≤ 4096) :
    Full.perform f s (.Let 29 (.Cast (.Copy 28) .U64 false)) =
      .ok {data := put s 29 (number sent .U64)} :=
  convert f h here ((Full.rangeEq ..).mp (extent small))

private theorem addWords {a b c : Int} (ar : Full.arith false 64 .Add a b = .ok c) :
    Full.binary .Add (number a .U64) (number b .U64) = .ok (number c .U64) := by
  change (do return number (← Full.arith false 64 .Add a b) .U64 : X Full.Value) = _
  rw [ar]
  rfl

private theorem addExact {x y z : Int} (f : Func) (h : Slots s) (a : s.locals[17]? = some (number x .U64))
    (b : s.locals[29]? = some (number y .U64)) (eq : x+y = z) (fit : Fits false 64 z) :
    Full.perform f s (.Let 30 addition) = .ok {data := put s 30 (number z .U64)} := by
  have ar : Full.arith false 64 .Add x y = .ok z := by rw [Full.arith,Full.exact,eq,if_pos fit]
  have val := addWords ar
  refine letStep f h (by decide) ?_ (numberLive ..)
  rw [addition,compute,copy a (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,copy b (numberLive ..) (numberFree ..),val]
  rfl

theorem increase (f : Func) (h : Slots s) (a : s.locals[17]? = some (number acc .U64))
    (b : s.locals[29]? = some (number sent .U64)) (within : acc + sent ≤ 4096) :
    Full.perform f s (.Let 30 addition) =
      .ok {data := put s 30 (number (acc+sent : Nat) .U64)} :=
  addExact f h a b (by omega) ((Full.rangeEq ..).mp (extent within))

theorem less (f : Func) (h : Slots s) (a : s.locals[28]? = some (number sent .Usize))
    (b : s.locals[23]? = some (number k .Usize)) :
    Full.perform f s (.Let 31 short) =
      .ok {data := put s 31 (bit (decide (sent < k)))} := by
  have val : Full.binary .Lt (number sent .Usize) (number k .Usize) =
      .ok (bit (decide (sent < k))) := by
    change Except.ok (bit (decide ((sent : Int) < k))) = _
    simp
  refine letStep f h (by decide) ?_ (bitLive ..)
  rw [short,compute,copy a (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,copy b (numberLive ..) (numberFree ..),val]
  rfl

theorem chooseExit {b : Bool} (f : Func) (here : s.locals[31]? = some (bit b)) (yes no : Block) :
    Full.perform f s (.If (.Copy 31) yes no) = .ok {data := s,advice := {condition := b}} := by
  rw [Full.perform,branch,copy here (bitLive _) (EchoReceive.bitFree _)]
  rfl

theorem decrease (f : Func) (h : Slots s) (a : s.locals[5]? = some (number u .Usize))
    (b : s.locals[23]? = some (number k .Usize)) (within : k ≤ u) (size : u ≤ 4096) :
    Full.perform f s (.Let 32 subtraction) =
      .ok {data := put s 32 (number (u-k : Nat) .Usize)} := by
  have fit : Fits false 64 ↑(u-k : Nat) := (Full.rangeEq ..).mp (extent (by omega))
  have diff : (u : Int) - k = ↑(u-k : Nat) := by omega
  have ar : Full.arith false 64 .Sub u k = .ok (↑(u-k : Nat)) := by
    rw [Full.arith,Full.exact,diff,if_pos fit]
  have val : Full.binary .Sub (number u .Usize) (number k .Usize) =
      .ok (number (u-k : Nat) .Usize) := by
    change (do return number (← Full.arith false 64 .Sub u k) .Usize : X Full.Value) = _
    rw [ar]
    rfl
  refine letStep f h (by decide) ?_ (numberLive ..)
  rw [subtraction,compute,copy a (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,copy b (numberLive ..) (numberFree ..),val]
  rfl

end Makoto.S1.Raw.Full.Goal.EchoWriteback
