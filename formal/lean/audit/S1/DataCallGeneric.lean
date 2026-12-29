import DataCallContextExchange

/-! The same swap with two runtime indices and a mutable byte slice of
    arbitrary representable length. Its code is independent of its inputs. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

open Exchange (swap span byte wordTy dst)

def loans : List Arg := [.Mut ⟨0,[.Index 3]⟩,.Mut ⟨0,[.Index 4]⟩]

def code : Block :=
  [⟨.BoundsCheck 3 (.Copy 1) dst,0,span⟩,
   ⟨.BoundsCheck 4 (.Copy 2) dst,1,span⟩,
   ⟨.Call none (.Fn 0) loans [],2,span⟩,
   ⟨.Return none,3,span⟩]

def caller : Func :=
  ⟨⟨"sample","exchange_at"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩],.Unit,
    [⟨.Source "xs" 0,.Slice byte,false,false,span⟩,⟨.Source "i" 0,wordTy,false,false,span⟩,
      ⟨.Source "j" 0,wordTy,false,false,span⟩,
      ⟨.Temp 0,wordTy,false,false,span⟩,⟨.Temp 1,wordTy,false,false,span⟩],
    [],[],none,[],[],some code,none,false,span⟩

def program : Program := ⟨"sample",["main.mkt"],[],[],[],[],[swap,caller],[],none⟩

def call (i j : Nat) : Point :=
  ⟨1,2,0,loans,{cur := [none,none,none,some (.int i),some (.int j)]},[.bin .ne (.int i) (.int j)]⟩

theorem duty : duties loans = [.differ 3 4] := by decide

theorem accepted : accepts places program = true := by cbv

theorem valid [Meaning] (i j : Nat) : Point.Valid (call i j) program ↔ i ≠ j := by
  constructor
  · rintro ⟨_,_,_,_,_,rows,_⟩
    have h := rows (seed program []) (by simp [call]) (by simp [call])
      (.bin .ne (.int i) (.int j)) (by simp [call])
    rintro rfl
    exact h rfl
  · intro ne
    refine ⟨caller,swap,rfl,rfl,rfl,?_,?_⟩
    · intro ρ _ _ t mem
      simp only [call,List.mem_singleton] at mem
      subst t
      simp [Image.int]
      omega
    · intro _ _ op h need
      change some HeapOp.MemSwap = some op at h
      cases h
      contradiction

def octet (x : UInt8) := number x.toNat .U8
def size (i : Nat) := number i .Usize
def array (xs : List UInt8) := Value.node .array (xs.map octet)
def values (xs : List UInt8) (i j : Nat) : List Value := [array xs,size i,size j]

structure Input (xs : List UInt8) (i j : Nat) : Prop where
  bound : xs.length < 2^64
  left : i < xs.length
  right : j < xs.length
  apart : i ≠ j

variable {xs : List UInt8} {i j : Nat}

theorem byteOk (x : UInt8) : Data.inRange .U8 x.toNat = true := by
  simp [Data.inRange,Data.signed,Data.bits]
  have bound : x.toNat < 256 := x.toNat_lt
  omega

theorem fitsSlice (holes : Bool) (small : xs.length < 2^64) :
    fits program holes 64 (.Slice byte) (array xs) = true := by
  simp [array,byte,fits,small,List.all_eq_true,octet,number,byteOk]

theorem liveSlice (xs : List UInt8) : (array xs).live = true := by
  simp [array,Value.live,Value.every,filled,List.all_eq_true,octet,number]

theorem noOwners (xs : List UInt8) : (array xs).owners = [] := by
  simp [array,Value.owners,Kind.owns,octet,number]

theorem inputSize (small : i < 2^64) : Data.inRange .Usize i = true := by
  simp [Data.inRange,Data.signed,Data.bits]
  omega

theorem Input.leftSize (h : Input xs i j) : i < 2^64 := Nat.lt_trans h.left h.bound
theorem Input.rightSize (h : Input xs i j) : j < 2^64 := Nat.lt_trans h.right h.bound

theorem admissible (h : Input xs i j) : Static.Admissible program caller (values xs i j) := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|_|_|k) v d a b
    · cases a; cases b; exact fitsSlice false h.bound
    · cases a; cases b; simpa [caller,size,wordTy,number,fits] using inputSize h.leftSize
    · cases a; cases b; simpa [caller,size,wordTy,number,fits] using inputSize h.rightSize
    · simp [values] at a
  · simp [values,liveSlice,size,number,Value.live,Value.every,filled]
  · simp [values,noOwners,size,number,Value.owners,Kind.owns]

theorem checked : function places program caller = true :=
  checkedAll accepted 1 caller rfl rfl

#print axioms accepted
#print axioms valid
#print axioms admissible
end Makoto.S1.Raw.Full.Calls.Separation.Generic
