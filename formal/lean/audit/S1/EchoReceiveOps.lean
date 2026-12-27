import EchoReceiveSite

/-! Exact local data steps around the receive. All numeric writes use
    Full.assign, including its effect on outstanding bounds tickets. -/
namespace Makoto.S1.Raw.Full.Goal.EchoReceive
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

def remaining : Rvalue := .Binary .Sub (.Const (.Int "4096" .Usize)) (.Copy 5)
def stop : Rvalue := .Binary .Le (.Copy 12) (.Const (.Int "0" .I64))
def total : Rvalue := .Binary .Add (.Copy 5) (.Copy 14)

variable {p : Schema.Program} {f : Func} {s : Store} {fd : Int} {bs : Host.Bytes} {u i j : Nat}
  {v : Full.Value} {z : Int} {t : IntTy} {b : Bool}

theorem numberLive (n : Int) (t : IntTy) : (number n t).live = true := by
  simp [number,Full.Value.live,Full.Value.every,filled]

theorem numberFree (n : Int) (t : IntTy) : (number n t).owners = [] := by
  simp [number,Full.Value.owners,Full.Kind.owns]

theorem bitLive (b : Bool) : (bit b).live = true := by
  simp [bit,Full.Value.live,Full.Value.every,filled]

theorem bitFree (b : Bool) : (bit b).owners = [] := by
  simp [bit,Full.Value.owners,Full.Kind.owns]

theorem set (h : Free s) (lt : i ≤ 16) (live : v.live = true) :
    Full.assign s ⟨i,[]⟩ v = some (put s i v) := by
  have inside : i < s.locals.length := Nat.lt_of_le_of_lt lt h.width
  have old := h.owners i s.locals[i] (List.getElem?_eq_getElem inside)
  simp [Full.assign,locate,resolve,Full.get,Full.patch,live,old,Store.replace,put,guard,inside]

theorem copy (here : s.locals[i]? = some v) (live : v.live = true) (free : v.owners = []) :
    readOperand s (.Copy i) = some (v,s) := by
  simp [readOperand,load,locate,here,resolve,Full.get,live,free,guard]

theorem execLet {rv : Rvalue} (f : Func) (h : Free s) (lt : i ≤ 16)
    (value : compute s rv = .ok (v,s)) (live : v.live = true) :
    Full.perform f s (.Let i rv) = .ok {data := put s i v} := by
  rw [Full.perform,value]
  change (do return {data := ← must (Full.assign s ⟨i,[]⟩ v)} : X Change) = _
  rw [set h lt live]
  rfl

theorem makeSpace (f : Func) (input : InputsOK s fd bs u) :
    Full.perform f s (.Let 10 remaining) = .ok {data := space s u} := by
  have c : readOperand s (.Const (.Int "4096" .Usize)) = some (number 4096 .Usize,s) := by cbv
  have fit : Fits false 64 ↑(4096-u : Nat) := (Full.rangeEq ..).mp (extent (Nat.sub_le 4096 u))
  have diff : (4096 : Int) - u = ↑(4096-u : Nat) := by have := input.ready.fits; omega
  have ar : Full.arith false 64 .Sub 4096 u = .ok (↑(4096-u : Nat)) := by
    rw [Full.arith,Full.exact,diff,if_pos fit]
  have val : Full.binary .Sub (number 4096 .Usize) (number u .Usize) =
      .ok (number (4096-u : Nat) .Usize) := by
    change (do return number (← Full.arith false 64 .Sub 4096 u) .Usize : X Full.Value) = _
    rw [ar]
    rfl
  refine execLet f input.toFree (by decide : 10 ≤ 16) ?_ (numberLive ..)
  rw [remaining,compute,c]
  simp only [must,bind,Except.bind,copy input.used (numberLive ..) (numberFree ..),val]
  rfl

theorem copyStatus (f : Func) (h : Free s) (here : s.locals[11]? = some (number z .I64)) :
    Full.perform f s (.Let 12 (.Use (.Copy 11))) = .ok {data := put s 12 (number z .I64)} := by
  refine execLet f h (by decide) ?_ (numberLive ..)
  rw [compute,copy here (numberLive ..) (numberFree ..)]
  rfl

theorem test (f : Func) (h : Free s) (here : s.locals[12]? = some (number z .I64)) :
    Full.perform f s (.Let 13 stop) = .ok {data := put s 13 (bit (decide (z ≤ 0)))} := by
  have c : readOperand s (.Const (.Int "0" .I64)) = some (number 0 .I64,s) := by cbv
  have val : Full.binary .Le (number z .I64) (number 0 .I64) = .ok (bit (decide (z ≤ 0))) := by rfl
  refine execLet f h (by decide) ?_ (bitLive ..)
  rw [stop,compute,copy here (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,c,val]
  rfl

theorem choose (f : Func) (here : s.locals[13]? = some (bit b)) (yes no : Block) :
    Full.perform f s (.If (.Copy 13) yes no) = .ok {data := s,advice := {condition := b}} := by
  rw [Full.perform,branch,copy here (bitLive _) (bitFree _)]
  rfl

theorem cast (f : Func) (h : Free s) (here : s.locals[12]? = some (number z .I64))
    (small : 0 < z ∧ z ≤ 4096) (dst : i ≤ 16) (ty : t = .Usize ∨ t = .U64) :
    Full.perform f s (.Let i (.Cast (.Copy 12) t false)) =
      .ok {data := put s i (number z.toNat t)} := by
  have ok : Fits (Data.signed t) (Data.bits t) z := by
    rcases ty with rfl|rfl <;> change 0 ≤ z ∧ z < 2^64 <;> omega
  refine execLet f h dst ?_ (numberLive ..)
  rw [compute,copy here (numberLive ..) (numberFree ..),Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  simp [must,number,bind,Except.bind,Full.convert,Full.exact,ok,pure,Except.pure]

private theorem addWords {a b c : Int} (ar : Full.arith false 64 .Add a b = .ok c) :
    Full.binary .Add (number a .Usize) (number b .Usize) = .ok (number c .Usize) := by
  change (do return number (← Full.arith false 64 .Add a b) .Usize : X Full.Value) = _
  rw [ar]
  rfl

theorem addExact {x y z : Int} (f : Func) (h : Free s) (a : s.locals[5]? = some (number x .Usize))
    (b : s.locals[14]? = some (number y .Usize)) (eq : x+y = z) (valid : Data.inRange .Usize z = true) :
    Full.perform f s (.Let 15 total) = .ok {data := put s 15 (number z .Usize)} := by
  have fit : Fits false 64 z := (Full.rangeEq ..).mp valid
  have ar : Full.arith false 64 .Add x y = .ok z := by rw [Full.arith,Full.exact,eq,if_pos fit]
  have val := addWords ar
  refine execLet f h (by decide) ?_ (numberLive ..)
  rw [total,compute,copy a (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,copy b (numberLive ..) (numberFree ..),val]
  rfl

theorem add (f : Func) (h : Free s) (a : s.locals[5]? = some (number u .Usize))
    (b : s.locals[14]? = some (number j .Usize)) (within : u+j ≤ 4096) :
    Full.perform f s (.Let 15 total) = .ok {data := put s 15 (number (u+j : Nat) .Usize)} :=
  addExact f h a b (by omega) (extent within)

theorem assignUsed (decl : declared p f = true) (h : Free s)
    (here : s.locals[15]? = some (number u .Usize)) :
    Full.perform f s (.Assign ⟨5,[]⟩ (.Copy 15)) = .ok {data := put s 5 (number u .Usize)} := by
  simp only [declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨d,found,mutable,localId⟩ := decl.1.1.1.2
  simp [Full.perform,found,must,bind,Except.bind,require,mutable,localId,
    copy here (numberLive ..) (numberFree ..),set h (by decide : 5 ≤ 16) (numberLive ..),
    pure,Except.pure]

end Makoto.S1.Raw.Full.Goal.EchoReceive
