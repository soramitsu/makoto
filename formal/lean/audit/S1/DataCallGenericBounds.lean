import DataCallGeneric

/-! The two checked indices, the tickets and their symbolic descriptions
    for any admissible input. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def cfg (n : Nat) : Config Window := ⟨⟨1,[.block ⟨code,n⟩],false,false⟩,[],n⟩
def run (b : Budget) (m : Store) := boot caller 1 m b

variable {xs : List UInt8} {i j : Nat} {b : Budget}

def startStore (xs : List UInt8) (i j : Nat) : Store :=
  {locals := values xs i j ++ [empty,empty]}
def firstStore (xs : List UInt8) (i j : Nat) : Store :=
  {locals := values xs i j ++ [size i,empty], tickets := [⟨0,[],3,xs.length,i⟩]}
def indexed (ys : List Value) (i j : Nat) : Store :=
  {locals := [.node .array ys,size i,size j,size i,size j],
    tickets := [⟨0,[],4,ys.length,j⟩,⟨0,[],3,ys.length,i⟩]}
abbrev callStore (xs : List UInt8) (i j : Nat) := indexed (xs.map octet) i j

theorem prepared (h : Input xs i j) : prepare program caller (values xs i j) = some (startStore xs i j) :=
  ready checked (admissible h)

theorem begins (h : Input xs i j) (depth : 0 < b.depth) :
    Begins program 1 (values xs i j) b caller (cfg 0) (startStore xs i j) :=
  ⟨depth,rfl,rfl,rfl,prepared h⟩

theorem shapedFirst (h : Input xs i j) : typed program caller (firstStore xs i j) = true := by
  simp [typed,caller,firstStore,values,Exchange.wordTy,fitsSlice true h.bound,size,number,fits,
    inputSize h.leftSize,inputSize h.rightSize]

theorem shapedCall (h : Input xs i j) : typed program caller (callStore xs i j) = true := by
  simp [typed,caller,callStore,indexed,Exchange.wordTy,size,number,fits,inputSize h.leftSize,
    inputSize h.rightSize,Exchange.byte,octet,h.bound,List.all_eq_true,byteOk]

theorem describes [Meaning] (h : Input xs i j) : (call i j).Describes program caller (callStore xs i j) := by
  refine ⟨?_,(fun _ => 0),seed program [],⟨seeded,?_,?_,shapedCall h,?_⟩,?_⟩
  · rintro (_|_|_|_|_|k) t present
    · contradiction
    · contradiction
    · contradiction
    · change some (size i) ≠ some empty
      intro h; cases h
    · change some (size j) ≠ some empty
      intro h; cases h
    · simp [index,caller] at present
  · simp [call]
  · rintro (_|_|_|_|_|k) t r
    · contradiction
    · contradiction
    · contradiction
    · cases r
      refine ⟨_,_,rfl,rfl,.int (fun _ => inputSize h.leftSize),.node rfl rfl ?_⟩
      rintro (_|k) <;> simp
    · cases r
      refine ⟨_,_,rfl,rfl,.int (fun _ => inputSize h.rightSize),.node rfl rfl ?_⟩
      rintro (_|k) <;> simp
    · simp [call] at r
  · rintro (_|_|_|_|_|k) t d ty r decl shape
    · contradiction
    · contradiction
    · contradiction
    · cases decl; contradiction
    · cases decl; contradiction
    · simp [caller] at decl
  · simp [call]

local macro "boundsStep" proof:term : tactic => `(tactic |
  simp [($proof),run,boot,perform,touched,moved,inside,Full.perform,Full.checked,require,must,readOperand,load,
    locate,resolve,get,Value.live,Value.every,filled,Value.owners,Kind.owns,rowAt,cut,Exchange.dst,
    Value.kind,Value.children,Kind.row,assign,patch,Store.replace,records,viewsOf,params,mutsOf,loansOf,
    startStore,firstStore,callStore,indexed,values,size,number,array,caller,program,
    Bind.bind,Except.bind,pure,Except.pure,guard])

theorem first (h : Input xs i j) (b : Budget) :
    effectAt machine engine program caller (run b (startStore xs i j)) (cfg 0).live.stack =
    .ok {data := run b (firstStore xs i j)} := by
  change perform program _ (.BoundsCheck 3 (.Copy 1) Exchange.dst) = _
  boundsStep h.left

theorem second (h : Input xs i j) (b : Budget) :
    effectAt machine engine program caller (run b (firstStore xs i j)) (cfg 1).live.stack =
    .ok {data := run b (callStore xs i j)} := by
  change perform program _ (.BoundsCheck 4 (.Copy 2) Exchange.dst) = _
  boundsStep h.right

#print axioms prepared
#print axioms describes
#print axioms first
#print axioms second
end Makoto.S1.Raw.Full.Calls.Separation.Generic
