import DataCallGeneric
import DataCallGenericPush

/-! A caller of the actual VecCapacity and VecPush records. Read the
    length and capacity of a borrowed vector, push one byte exactly
    when space remains, and report whether the push was taken. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Capacity
open Exchange (span byte wordTy dst)

def readCap : Func := (Heap.Contracts.record byte "u8" .VecCapacity).getD Exchange.swap
def push : Func := (Heap.Contracts.record byte "u8" .VecPush).getD Exchange.swap

theorem capacityRecord : Heap.Contracts.record byte "u8" .VecCapacity = some readCap := rfl
theorem pushRecord : Heap.Contracts.record byte "u8" .VecPush = some push := rfl

def args : List Arg := [.Mut dst,.Value (.Copy 1)]
def add : Block := [⟨.Call none (.Fn 1) args [],4,span⟩,⟨.Return (some (.Copy 4)),5,span⟩]
def keep : Block := [⟨.Return (some (.Copy 4)),6,span⟩]
def body : Block :=
  [⟨.Let 2 (.Len dst),0,span⟩,
   ⟨.Call (some 3) (.Fn 0) [.Shared dst] [],1,span⟩,
   ⟨.Let 4 (.Binary .Lt (.Copy 2) (.Copy 3)),2,span⟩,
   ⟨.If (.Copy 4) add keep,3,span⟩]

def entry : Func :=
  ⟨⟨"sample","push_if_room"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩],.Bool,
    [⟨.Source "v" 0,.Vec byte,false,false,span⟩,⟨.Source "x" 0,byte,false,false,span⟩,
      ⟨.Temp 0,wordTy,false,false,span⟩,⟨.Temp 1,wordTy,false,false,span⟩,
      ⟨.Temp 2,.Bool,false,false,span⟩],[],[],none,[],[],some body,none,false,span⟩
def p : Program := ⟨"sample",["main.mkt"],[],[],[],[],[readCap,push,entry],[],none⟩

theorem accepted : accepts places p = true := by cbv

theorem checked : function places p entry = true := checkedAll accepted 2 entry rfl rfl

structure Input where
  id : Option Nat
  cap : Nat
  xs : List UInt8
  x : UInt8
  bound : xs.length ≤ cap
  small : cap < 2^64

namespace Input
variable (a : Input)

def vector (xs : List UInt8) := Value.node (.vec a.id a.cap) (xs.map octet)
def values := [a.vector a.xs,octet a.x]
def room := decide (a.xs.length < a.cap)
def result := if a.room then a.xs ++ [a.x] else a.xs

def frame (xs : List UInt8) (u v w : Value) : Store :=
  {locals := [a.vector xs,octet a.x,u,v,w]}
def initial := a.frame a.xs empty empty empty
def measured := a.frame a.xs (size a.xs.length) empty empty
def queried := a.frame a.xs (size a.xs.length) (size a.cap) empty
def guarded := a.frame a.xs (size a.xs.length) (size a.cap) (bit a.room)
def final := a.frame a.result (size a.xs.length) (size a.cap) (bit a.room)

theorem validResult : a.result.length ≤ a.cap := by
  have := a.bound
  unfold result room
  split <;> simp_all <;> omega

theorem vectorFits (holes : Bool) {xs : List UInt8} (bound : xs.length ≤ a.cap) :
    fits p holes 64 (.Vec byte) (a.vector xs) = true := by
  simp [vector,byte,fits,bound,a.small,List.all_eq_true,octet,number,byteOk]

theorem vectorLive (xs : List UInt8) : (a.vector xs).live = true := by
  simp [vector,Value.live,Value.every,filled,List.all_eq_true,octet,number]

theorem admissible : Static.Admissible p entry a.values := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|_|k) v d x y
    · cases x; cases y; exact a.vectorFits false a.bound
    · cases x; cases y; simp [byte,octet,number,fits,byteOk]
    · simp [values] at x
  · simp [values,vectorLive,octet,number,Value.live,Value.every,filled]
  · have none := noOwners a.xs
    simp only [array,Value.owners,Kind.owns,List.nil_append] at none
    simp [values,vector,octet,number,Value.owners,Kind.owns,none]
    cases a.id <;> simp

theorem prepared : prepare p entry a.values = some a.initial := ready checked a.admissible

end Input

def cfg (n : Nat) : Config Window := ⟨⟨2,[.block ⟨body,n⟩],false,false⟩,[],n⟩
def arm (test : Bool) (n : Nat) : Config Window :=
  ⟨⟨2,[.block ⟨if test then add else keep,n⟩,.block ⟨body,4⟩],false,false⟩,[],4+n⟩
def state (b : Budget) (m : Store) := boot entry 2 m b

theorem begins (a : Input) {b : Budget} (depth : 0 < b.depth) :
    Begins p 2 a.values b entry (cfg 0) a.initial := ⟨depth,rfl,rfl,rfl,a.prepared⟩

#print axioms accepted
#print axioms Input.admissible
#print axioms begins

end Capacity
end Makoto.S1.Raw.Full.Calls.Separation.Generic
