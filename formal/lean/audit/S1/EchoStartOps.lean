import EchoReceiveCode

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def bytes (n : Nat) : Host.Bytes := List.replicate n 0

def array : Rvalue := .Repeat (.Const (.Int "0" .U8)) 4096
def zero (t : IntTy) : Rvalue := .Use (.Const (.Int "0" t))
def check : Rvalue := .Binary .Lt (.Copy 6) (.Const (.Int "1000000" .U64))
def addOne : Rvalue := .Binary .Add (.Copy 6) (.Const (.Int "1" .U64))
def full : Rvalue := .Binary .Eq (.Copy 5) (.Const (.Int "4096" .Usize))
def test (sp : Span) : StmtKind := .If (.Copy 9) [⟨.Break 0,9,sp⟩] []

variable {p : Schema.Program} {f : Func} {s : Store} {u n : Nat}
  {m : Calls.State} {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs}

theorem zeroReady : EchoBuffer.Ready (integers (bytes 4096)) 0 := by
  have size : ∀ k, (integers (bytes k)).length = k := by
    intro k
    rw [integers,bytes,List.length_map,List.length_replicate]
  refine ⟨size _,?_,by decide⟩
  intro i lo hi
  unfold Makoto.Seq.len at hi
  rw [← Int.toNat_of_nonneg lo] at hi ⊢
  have small : i.toNat < (integers (bytes 4096)).length := by omega
  rw [EchoBuffer.index _ _ small]
  have byte : ∀ k j, ∀ h : j < (integers (bytes k)).length,
      (integers (bytes k))[j] = 0 := by
    intro k j h
    simp [integers,bytes]
  rw [byte]
  omega

theorem initBuffer (f : Func) (free : Free s) :
    Full.perform f s (.Let 4 array) = .ok {data := put s 4 (HostLive.encode (bytes 4096))} := by
  have c : readOperand s (.Const (.Int "0" .U8)) = some (number 0 .U8,s) := by cbv
  have data : ∀ k, HostLive.encode (bytes k) = .node .array (List.replicate k (number 0 .U8)) := by
    intro k
    rw [HostLive.encode,bytes,List.map_replicate]
    rfl
  refine execLet f free (by decide) ?_ (encodeLive _)
  rw [array,compute,c,data]
  simp only [must,bind,Except.bind,numberFree]
  rfl

theorem usedZero (f : Func) (free : Free s) :
    Full.perform f s (.Let 5 (zero .Usize)) = .ok {data := put s 5 (number 0 .Usize)} := by
  have c : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
  refine execLet f free (by decide) ?_ (numberLive ..)
  rw [zero,compute,c]
  rfl

theorem roundsZero (f : Func) (free : Free s) :
    Full.perform f s (.Let 6 (zero .U64)) = .ok {data := put s 6 (number 0 .U64)} := by
  have c : readOperand s (.Const (.Int "0" .U64)) = some (number 0 .U64,s) := by cbv
  refine execLet f free (by decide) ?_ (numberLive ..)
  rw [zero,compute,c]
  rfl

theorem lt (f : Func) (free : Free s) (here : s.locals[6]? = some (number n .U64)) :
    Full.perform f s (.Let 7 check) = .ok {data := put s 7 (bit (decide (n < 1000000)))} := by
  have c : readOperand s (.Const (.Int "1000000" .U64)) = some (number 1000000 .U64,s) := by cbv
  have val : Full.binary .Lt (number n .U64) (number 1000000 .U64) =
      .ok (bit (decide (n < 1000000))) := by
    rw [show decide (n < 1000000) = decide ((n : Int) < 1000000) by simp [show ((n : Int) < 1000000) ↔ n < 1000000 by omega]]
    rfl
  refine execLet f free (by decide) ?_ (bitLive ..)
  rw [check,compute,EchoReceive.copy here (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,c,val]
  rfl

private theorem addWords {a b c : Int} (ar : Full.arith false 64 .Add a b = .ok c) :
    Full.binary .Add (number a .U64) (number b .U64) = .ok (number c .U64) := by
  change (do return number (← Full.arith false 64 .Add a b) .U64 : X Full.Value) = _
  rw [ar]
  rfl

private theorem bump {x y z : Int} (f : Func) (free : Free s)
    (here : s.locals[6]? = some (number x .U64))
    (c : readOperand s (.Const (.Int "1" .U64)) = some (number y .U64,s))
    (eq : x+y = z) (fit : Full.Fits false 64 z) :
    Full.perform f s (.Let 8 addOne) = .ok {data := put s 8 (number z .U64)} := by
  have ar : Full.arith false 64 .Add x y = .ok z := by
    rw [Full.arith,Full.exact,eq,if_pos fit]
  have val := addWords ar
  refine execLet f free (by decide) ?_ (numberLive ..)
  rw [addOne,compute,EchoReceive.copy here (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,c,val]
  rfl

theorem increment (f : Func) (free : Free s) (here : s.locals[6]? = some (number n .U64))
    (room : n < 1000000) :
    Full.perform f s (.Let 8 addOne) = .ok {data := put s 8 (number (n+1 : Nat) .U64)} := by
  have c : readOperand s (.Const (.Int "1" .U64)) = some (number 1 .U64,s) := by cbv
  have fit : Full.Fits false 64 ↑(n+1 : Nat) := by
    simp only [Full.Fits,Bool.false_eq_true,if_false]
    omega
  exact bump f free here c (by omega) fit

theorem assignRounds (who : Caller p f m) (writable : Calls.writable f 6 = true)
    (free : Free s) (here : s.locals[8]? = some (number n .U64)) :
    Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Assign ⟨6,[]⟩ (.Copy 8)) =
      .ok {data := ⟨Machine.put m (put s 6 (number n .U64)),w,rs⟩} := by
  simp [Machine.perform,Machine.marked,Machine.ordinary,Machine.put,Calls.perform,who.active,
    who.fn,must,bind,Except.bind,who.views,Calls.inside,Calls.write,require,writable,
    EchoReceive.copy here (numberLive ..) (numberFree ..),EchoReceive.set free
      (by decide : 6 ≤ 16) (numberLive ..),pure,Except.pure]

theorem filled (f : Func) (free : Free s) (here : s.locals[5]? = some (number u .Usize)) :
    Full.perform f s (.Let 9 full) = .ok {data := put s 9 (bit (decide (u = 4096)))} := by
  have c : readOperand s (.Const (.Int "4096" .Usize)) = some (number 4096 .Usize,s) := by cbv
  have val : Full.binary .Eq (number u .Usize) (number 4096 .Usize) =
      .ok (bit (decide (u = 4096))) := by
    rw [show decide (u = 4096) = decide ((u : Int) = 4096) by simp [show ((u : Int) = 4096) ↔ u = 4096 by omega]]
    simp [Full.binary,number,Full.Value.owners,Full.Kind.owns,kin,require,same,sameAll]
    rfl
  refine execLet f free (by decide) ?_ (bitLive ..)
  rw [full,compute,EchoReceive.copy here (numberLive ..) (numberFree ..)]
  simp only [must,bind,Except.bind,c,val]
  rfl

theorem branchBit {b : Bool} (f : Func) (here : s.locals[9]? = some (bit b)) (sp : Span) :
    Full.perform f s (test sp) = .ok {data := s,advice := {condition := b}} := by
  rw [test,Full.perform,branch,EchoReceive.copy here (bitLive ..) (bitFree ..)]
  rfl

#print axioms initBuffer
#print axioms increment
#print axioms assignRounds
end Makoto.S1.Raw.Full.Goal.EchoStart
