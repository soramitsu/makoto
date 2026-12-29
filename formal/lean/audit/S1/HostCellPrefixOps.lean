import HostCellPrefixIndex

/-! Scalar results in the second and later tests, the increment, and
    the final comparison with the fixed capacity use the updated store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m u : Mem} {xs : List Int}
    {i j k : Nat} {v : Raw.Full.Value} {rv : Schema.Rvalue} {b : Bool} {s : Store}


def move : Schema.Rvalue := .Load ⟨2,[]⟩
def addOne : Schema.Rvalue := .Binary .Add (.Copy 11) (.Const (.Int "1" .Usize))
def assign : StmtKind := .Assign ⟨2,[]⟩ (.Copy 12)
def finalEq : Schema.Rvalue := .Binary .Eq (.Copy 2) (.Copy 1)

theorem Slots.save (ok : Slots p f m) (idx : slot m 2 = some (word i)) :
    HostLive.Machine.perform p m (.Let 11 move) = .ok {data := change m 11 (word i)} := by
  refine ok.write (by decide) (by decide) (by decide) ?_ (numberLive ..)
  unfold slot at idx
  simp [move,compute,Raw.Full.load,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,idx,
    word,guard,bind,Except.bind,must,require,pure,Except.pure]

private theorem sum {a b c : Int} (ar : Raw.Full.arith false 64 .Add a b = .ok c) :
    Raw.Full.binary .Add (number a .Usize) (number b .Usize) = .ok (number c .Usize) := by
  change (do return number (← Raw.Full.arith false 64 .Add a b) .Usize : X Raw.Full.Value) = _
  rw [ar]
  rfl

private theorem literalOne (s : Store) : readOperand s (.Const (.Int "1" .Usize)) =
    some (number 1 .Usize,s) := by cbv

private theorem plusOne (i : Nat) (early : i < 4096) :
    Raw.Full.binary .Add (word i) (number 1 .Usize) = .ok (word (i+1)) := by
  have fit : Fits false 64 ((i+1 : Nat) : Int) :=
    (Raw.Full.rangeEq ..).mp (EchoReceive.extent early)
  have ar : Raw.Full.arith false 64 .Add i 1 = .ok ((i+1 : Nat) : Int) := by
    rw [Raw.Full.arith,Raw.Full.exact,show (i : Int) + 1 = ((i+1 : Nat) : Int) by omega,if_pos fit]
  exact sum ar

private theorem readTwo {x y z : Raw.Full.Value} {op : BinOp} {a b : Schema.Operand}
    (first : readOperand s a = some (x,s)) (second : readOperand s b = some (y,s))
    (eq : Raw.Full.binary op x y = .ok z) : compute s (.Binary op a b) = .ok (z,s) := by
  rw [compute,first]
  simp only [must,bind,Except.bind,second,eq]
  rfl

theorem Slots.add (ok : Slots p f m) (idx : slot m 11 = some (word i)) (early : i < 4096) :
    HostLive.Machine.perform p m (.Let 12 addOne) = .ok {data := change m 12 (word (i+1))} := by
  have eq := plusOne i early
  refine ok.write (by decide) (by decide) (by decide) ?_ (numberLive ..)
  exact readTwo (copy idx (numberLive ..) (EchoReceive.numberFree ..)) (literalOne _) eq

theorem Slots.saveNew (ok : Slots p f m) (idx : slot m 12 = some (word i)) :
    HostLive.Machine.perform p m Prefix.assign = .ok {data := change m 2 (word i)} := by
  have safe : ((Calls.touched Prefix.assign).all fun l => !m.calls.live.views.contains l) = true := by
    rw [ok.views]; decide
  unfold Prefix.assign at safe
  simp only [Prefix.assign,HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Calls.perform,ok.who,safe,Calls.inside,Calls.write,ok.writable,
    copy idx (numberLive ..) (EchoReceive.numberFree ..),must,require,bind,Except.bind,pure,
    Except.pure,ok.assign (by decide : 2 ≤ 2) (by decide) (numberLive ..)]
  rfl

theorem Slots.measure (ok : Slots p f m) (arr : slot m 0 = some (EchoParse.input xs)) :
    HostLive.Machine.perform p m (.Let 3 (.Len ⟨0,[]⟩)) =
      .ok {data := change m 3 (word xs.length)} := by
  refine ok.write (by decide) (by decide) (by decide) ?_ (numberLive ..)
  unfold slot at arr
  simp [word,compute,rowAt,Raw.Full.cut,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,arr,
    EchoParse.input,Raw.Full.Value.kind,Raw.Full.Value.children,Raw.Full.Kind.row,guard,
    bind,Except.bind,must,pure,Except.pure]

theorem Slots.less {n : Nat} (ok : Slots p f m) (left : slot m 2 = some (word i))
    (right : slot m j = some (word n)) (lo : 2 ≤ k) (hi : k ≤ 13) :
    HostLive.Machine.perform p m (.Let k (.Binary .Lt (.Copy 2) (.Copy j))) =
      .ok {data := change m k (bit (decide (i < n)))} := by
  have safe : ((Calls.touched (.Let k (.Binary .Lt (.Copy 2) (.Copy j)))).all
      fun l => ![0].contains l) = true := by
    simp [Calls.touched,Calls.taken,Calls.moved,show k ≠ 0 by omega]
  have val : Raw.Full.binary .Lt (word i) (word n) = .ok (bit (decide (i < n))) := by
    change Except.ok (bit (decide ((i : Int) < n))) = _
    simp
  refine ok.write lo hi safe ?_ (bitLive ..)
  rw [compute,copy left (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,copy right (numberLive ..) (EchoReceive.numberFree ..),val]
  rfl

theorem Slots.endTest (ok : Slots p f m) (idx : slot m 2 = some (word i))
    (size : slot m 1 = some (word 4096)) (early : i < 4096) :
    HostLive.Machine.perform p m (.Let 13 finalEq) = .ok {data := change m 13 (bit false)} := by
  have val : Raw.Full.binary .Eq (word i) (word 4096) = .ok (bit false) := by
    simp [word,Raw.Full.binary,number,Raw.Full.kin,Raw.Full.Value.kind,Raw.Full.Value.owners,
      Raw.Full.Kind.owns,Raw.Full.same,Raw.Full.sameAll,require,bind,Except.bind,pure,Except.pure,
      show (i : Int) ≠ 4096 by omega]
  refine ok.write (by decide) (by decide) (by decide) ?_ (bitLive ..)
  rw [finalEq,compute,copy idx (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,copy size (numberLive ..) (EchoReceive.numberFree ..),val]
  rfl

theorem Slots.accept (ok : Slots p f m) (yes : slot m 6 = some (bit true)) :
    HostLive.Machine.perform p m (.Let 5 (.Use (.Copy 6))) =
      .ok {data := change m 5 (bit true)} := by
  refine ok.write (by decide) (by decide) (by decide) ?_ (bitLive ..)
  rw [compute,copy yes (bitLive _) (bitFree _)]
  rfl

theorem Slots.decline (ok : Slots p f m) :
    HostLive.Machine.perform p m (.Let 5 (.Use (.Const (.Bool false)))) =
      .ok {data := change m 5 (bit false)} := by
  refine ok.write (by decide) (by decide) (by decide) ?_ (bitLive ..)
  rfl

#print axioms Slots.save
#print axioms Slots.add
#print axioms Slots.saveNew
#print axioms Slots.measure
#print axioms Slots.less
#print axioms Slots.endTest
#print axioms Slots.accept
#print axioms Slots.decline
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
