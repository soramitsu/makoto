import SharedHeapCore
import DataBytes

/-! Actual Core example. A moved Box<i64> is either retired immediately
    or transferred to a Shared cell. The success arm clones the handle,
    moves the clone, and drops both aliases. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def abi : Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩

def signature (f : Func) : Bool :=
  (match f.params,f.ret with | [⟨0,.Value⟩],.Unit => true | _,_ => false) &&
  f.intrinsic.isNone && !f.mayDiverge && f.requires.isEmpty && f.ensures.isEmpty &&
  decide (f.effects = [.Alloc]) && (f.locals.length == 5) &&
  typedAt f 0 abi.ty && typedAt f 1 (.Option (.Shared abi.ty)) &&
  typedAt f 2 (.Shared abi.ty) && typedAt f 3 (.Shared abi.ty) && typedAt f 4 (.Shared abi.ty)

def route : Raw.Block → Option (Nat × Nat)
  | [⟨.Call (some 1) (.Fn i) [.Value (.Move 0)] [],0,_⟩,
     ⟨.Switch (.Move 1)
       [⟨.Bind 1 [some 2],
         [⟨.Call (some 3) (.Fn j) [.Shared ⟨2,[]⟩] [],2,_⟩,
          ⟨.Let 4 (.Use (.Move 3)),3,_⟩,
          ⟨.Drop ⟨4,[]⟩,4,_⟩,⟨.Drop ⟨2,[]⟩,5,_⟩]⟩,⟨.None,[]⟩],1,_⟩,
     ⟨.Return none,6,_⟩] => some (i,j)
  | _ => none

def check (p : Schema.Program) (f : Func) : Bool :=
  signature f && match f.body.bind route with
  | some (i,j) => linkedOp p abi i .SharedTryNew && linkedOp p abi j .SharedClone
  | none => false

def verify (bs : List UInt8) (fid : Nat) : Bool :=
  (decodeAll bs).any fun p => (p.fns[fid]?).any (check p)

def start (x : Full.Value) (next : Nat) (stock : List Nat) : State :=
  ⟨⟨⟨[x,empty,empty,empty,empty],[],[]⟩,next,stock⟩,[]⟩

def stop (paid : List Nat) (next : Nat) (stock : List Nat) : State :=
  ⟨⟨⟨[empty,empty,empty,empty,empty],paid,[]⟩,next,stock⟩,[]⟩

def walk (p : Schema.Program) (f : Func) (oracle : Heap.Oracle)
    (s : State) : Raw.Block → Option State
  | [first,branch,⟨.Return none,_,_⟩] => do
    let t ← effect p f abi oracle s first.kind
    let (u,body) ← choose f abi t branch.kind
    sequence p f abi oracle u body
  | _ => none

variable {p : Schema.Program} {f : Func} {code : Raw.Block} {s t : State}
    {oracle : Heap.Oracle} {i j : Nat}

theorem walkKept (valid : Good s) (ok : walk p f oracle s code = some t) : Kept s t := by
  unfold walk at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,first,_,_,branch,rest⟩ := ok
  have a := effectKept valid first
  have b := chooseKept a.1 branch
  exact (a.trans b).trans (sequenceKept b.1 rest)

def result (oracle : Heap.Oracle) (next id owner : Nat) (rest : List Nat) :=
  if oracle next then stop [id,owner] (next+1) rest else stop [owner] (next+1) (id::rest)

/-- Only the allocation consumes a response. Both branches finish with
    no live roots. Retirement order records whether the cell was made. -/
theorem outcomes (sig : signature f = true) (path : route code = some (i,j))
    (newOp : linkedOp p abi i .SharedTryNew = true) (cloneOp : linkedOp p abi j .SharedClone = true)
    (oracle : Heap.Oracle) (next id owner : Nat) (rest : List Nat)
    (n : Int) (range : Data.inRange .I64 n = true) :
    walk p f oracle (start (boxed owner (number n .I64)) next (id::rest)) code =
      some (result oracle next id owner rest) := by
  unfold route at path
  split at path <;> try contradiction
  cases path
  simp only [signature,Bool.and_eq_true,decide_eq_true_eq] at sig
  obtain ⟨⟨⟨⟨⟨⟨⟨_,eff⟩,_⟩,_⟩,opt⟩,one⟩,two⟩,three⟩ := sig
  have fit : fits p false 64 abi.ty (boxed owner (number n .I64)) = true := by
    change (decide ((IntTy.I64) = .I64) && Data.inRange .I64 n) = true
    rw [range]
    rfl
  have read : readOperand (start (boxed owner (number n .I64)) next (id::rest)).data.store (.Move 0) =
      some (boxed owner (number n .I64),(stop [] next (id::rest)).data.store) := by
    have yes : (boxed owner (number n .I64)).live = true := by
      simp [Value.live,boxed,number,Value.every,filled]
    simp [readOperand,load,locate,resolve,get,start,stop,yes,Store.replace,guard]
  have make : allocate oracle (start (boxed owner (number n .I64)) next (id::rest)) 1 (.Move 0) =
      some (if oracle next then
        ⟨⟨(stop [] next rest).data.store,next+1,rest⟩,
          [.pending 1 (some ⟨id,boxed owner (number n .I64)⟩)]⟩
      else ⟨⟨(stop [owner] next rest).data.store,next+1,id::rest⟩,[.pending 1 none]⟩) := by
    unfold allocate
    rw [read]
    have owned : (boxed owner (number n .I64)).owners = [owner] := by
      simp [boxed,number,Value.owners,Kind.owns]
    cases h : oracle next <;>
      simp [start,Heap.run,h,denied,drawn,stop,owned,guard,free,away,State.roots,Calls.moved,Value.kind,Value.children]
  have own : (boxed owner (number n .I64)).owners = [owner] := by
    simp [boxed,number,Value.owners,Kind.owns]
  cases answer : oracle next <;>
    simp [walk,effect,choose,sequence,eff,newOp,cloneOp,opt,one,two,three,read,fit,make,
      guard,result,answer,pick,Entry.roots,drop,expose,alias,Heap.run,free,State.roots,stop,Value.kind,Value.children,move,
      remove,SharedHeap.rest,retire,Entry.ids,Cell.ids,own]

end Makoto.S1.Raw.Full.SharedHeap.Example
