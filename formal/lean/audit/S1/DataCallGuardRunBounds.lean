import DataCallGuardSwap
import DataCallGenericSwap

/-! The two checked indices in the guarded program. Representability
    alone suffices to start. Each failed bounds check has its own site. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema Goal
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

abbrev P := program .correct
abbrev F := caller .correct
abbrev bytes := wire .correct
abbrev root := body .correct
abbrev mem (b : Budget) (m : Store) := boot F 1 m b
def cfg (n : Nat) : Config Window := ⟨⟨1,[.block ⟨root,n⟩],false,false⟩,[],n⟩

structure Small (xs : List UInt8) (i j : Nat) : Prop where
  len : xs.length < 2^64
  left : i < 2^64
  right : j < 2^64

variable {xs : List UInt8} {i j : Nat} {b : Budget}

def startStore (xs : List UInt8) (i j : Nat) : Store :=
  {locals := Generic.values xs i j ++ [empty,empty,empty,empty]}
def firstStore (xs : List UInt8) (i j : Nat) : Store :=
  {locals := Generic.values xs i j ++ [Generic.size i,empty,empty,empty], tickets := [⟨0,[],3,xs.length,i⟩]}
def indexed (ys : List Value) (i j : Nat) (v : Value) : Store :=
  {locals := [.node .array ys,Generic.size i,Generic.size j,Generic.size i,Generic.size j,v,empty],
   tickets := [⟨0,[],4,ys.length,j⟩,⟨0,[],3,ys.length,i⟩]}
abbrev state (xs : List UInt8) (i j : Nat) (v : Value) := indexed (xs.map octet) i j v

theorem decoded : decodeAt (bytes.length+1) bytes = some P := by
  have ok := passed
  simp only [checkedCore,Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,_,rfl⟩ := ok
  exact read

theorem begins (h : Small xs i j) (depth : 0 < b.depth) :
    Begins P 1 (Generic.values xs i j) b F (cfg 0) (startStore xs i j) :=
  ⟨depth,rfl,rfl,rfl,Calls.ready (checkedAll (accepted .correct) 1 F rfl rfl)
    (admissible h.len h.left h.right)⟩

theorem shaped (b : Budget) (m : Store) (shape : typed P F m = true) :
    engine.shape P F (mem b m) = true :=
  (bootShape (p := P) (f := F) (fid := 1) (b := b) (g := F) (input := noInput) rfl).trans shape

theorem shapedFirst (h : Small xs i j) : typed P F (firstStore xs i j) = true := by
  simp [typed,F,caller,firstStore,Generic.values,Exchange.wordTy,Generic.size,number,fits,inputSize h.left,
    inputSize h.right,Exchange.byte,array,octet,h.len,List.all_eq_true,byteOk,empty]

theorem shapedSecond (h : Small xs i j) : typed P F (state xs i j empty) = true := by
  simp [typed,F,caller,state,indexed,Exchange.wordTy,Generic.size,number,fits,inputSize h.left,
    inputSize h.right,Exchange.byte,octet,h.len,List.all_eq_true,byteOk,empty]

theorem shapedTest (h : Small xs i j) (flag : Bool) : typed P F (state xs i j (bit flag)) = true := by
  simp [typed,F,caller,state,indexed,Exchange.wordTy,Generic.size,number,fits,inputSize h.left,
    inputSize h.right,Exchange.byte,octet,h.len,List.all_eq_true,byteOk,empty,bit]

local macro "boundsStep" proof:term : tactic => `(tactic |
  simp [($proof),mem,boot,perform,touched,moved,inside,Full.perform,Full.checked,require,must,readOperand,load,
    locate,resolve,get,Value.live,Value.every,filled,Value.owners,Kind.owns,rowAt,cut,Exchange.dst,
    Value.kind,Value.children,Kind.row,assign,patch,Store.replace,records,viewsOf,params,mutsOf,loansOf,
    startStore,firstStore,state,indexed,Generic.values,Generic.size,number,array,F,P,caller,program,
    Bind.bind,Except.bind,pure,Except.pure,guard])

theorem first (left : i < xs.length) (b : Budget) :
    effectAt machine engine P F (mem b (startStore xs i j)) (cfg 0).live.stack =
    .ok {data := mem b (firstStore xs i j)} := by
  change perform P _ (.BoundsCheck 3 (.Copy 1) Exchange.dst) = _
  boundsStep left

theorem second (right : j < xs.length) (b : Budget) :
    effectAt machine engine P F (mem b (firstStore xs i j)) (cfg 1).live.stack =
    .ok {data := mem b (state xs i j empty)} := by
  change perform P _ (.BoundsCheck 4 (.Copy 2) Exchange.dst) = _
  boundsStep right

theorem firstFail (left : ¬ i < xs.length) (b : Budget) :
    effectAt machine engine P F (mem b (startStore xs i j)) (cfg 0).live.stack = .error .bounds := by
  change perform P _ (.BoundsCheck 3 (.Copy 1) Exchange.dst) = _
  boundsStep left

theorem secondFail (right : ¬ j < xs.length) (b : Budget) :
    effectAt machine engine P F (mem b (firstStore xs i j)) (cfg 1).live.stack = .error .bounds := by
  change perform P _ (.BoundsCheck 4 (.Copy 2) Exchange.dst) = _
  boundsStep right

#print axioms decoded
#print axioms begins
#print axioms first
#print axioms second
#print axioms firstFail
#print axioms secondFail
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
