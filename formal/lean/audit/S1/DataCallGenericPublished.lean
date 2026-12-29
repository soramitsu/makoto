import DataCallGeneric

/-! Exercise a demanding intrinsic with the published SliceSwap record.
    A symbolic array and its two index bounds suffice for both clauses
    on the actual loan. Equal positions are permitted. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

namespace Published

open Exchange (byte span wordTy)
def builtin : Func := (Heap.Contracts.record byte "u8" .SliceSwap).getD Exchange.swap

theorem record : Heap.Contracts.record byte "u8" .SliceSwap = some builtin := by rfl

def args : List Arg := [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)]
def body : Block := [⟨.Call none (.Fn 0) args [],0,span⟩,⟨.Return none,1,span⟩]
def entry : Func :=
  ⟨⟨"sample","slice_indices"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩],.Unit,
    [⟨.Source "xs" 0,.Slice byte,false,false,span⟩,⟨.Source "i" 0,wordTy,false,false,span⟩,
      ⟨.Source "j" 0,wordTy,false,false,span⟩],
    [],[],none,[],[],some body,none,false,span⟩
def p : Program := ⟨"sample",["main.mkt"],[],[],[],[],[builtin,entry],[],none⟩

theorem accepted : accepts places p = true := by cbv

def contents := Term.var (.free 0 (.Slice byte))
def within (i : Nat) := Term.bin .lt (.int i) (.len contents)

def point (i j : Nat) : Point :=
  ⟨1,0,0,args,{cur := [some contents,some (.int i),some (.int j)],facts := [within i,within j]},[]⟩

variable {s : Store} {i j k : Nat} {vs : List Value} {xs : List UInt8} {m : Store} {looks : Loans} {back : Targets}

theorem slot {s : Store} (h : s.nat k = some i) : s.locals[k]? = some (size i) := by
  simp only [Store.nat,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨v,atK,h⟩ := h
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,ok,rfl⟩ := h
  simp only [size,number,Int.toNat_of_nonneg ok]
  exact atK

theorem actual (zero : s.locals[0]? = some (.node .array vs)) (one : s.locals[1]? = some (size i))
    (two : s.locals[2]? = some (size j)) (len : s.locals.length = 3) :
    s.locals = [.node .array vs,size i,size j] := by
  apply List.ext_getElem?
  rintro (_|_|_|k)
  · exact zero
  · exact one
  · exact two
  · rw [List.getElem?_eq_none (by omega)]
    simp

theorem closedLoan {raw : List Value}
    (slots : s.locals = [.node .array raw,size i,size j])
    (lent : lend p (elems p builtin) s 0 builtin.params args = some (vs,looks,back,m)) :
    vs = [.node .array raw,size i,size j] := by
  have formals : builtin.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] := rfl
  have sliced : elems p builtin 0 = true := rfl
  have liveSize (n : Nat) : (size n).live = true := by simp [size,number,Value.live,Value.every,filled]
  have clear (n : Nat) : (size n).owners = [] := by simp [size,number,Value.owners,Kind.owns]
  cases live : (Value.node .array raw).live <;>
    simp [formals,args,lend,pass,sliced,Full.take,partly,rowAt,cut,Full.locate,resolve,get,slots,Value.kind,
      Kind.row,Value.children,Row.value,Row.fill,Store.replace,guard,live,patch,readOperand,load,clear,
      liveSize,show (failure : Option Unit) = none by rfl] at lent
  exact lent.1.symm

theorem impossible (zero : s.locals[0]? = some empty)
    (lent : lend p (elems p builtin) s 0 builtin.params args = some (vs,looks,back,m)) : False := by
  have formals : builtin.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] := rfl
  have sliced : elems p builtin 0 = true := rfl
  simp [formals,args,lend,pass,sliced,Full.take,partly,rowAt,cut,Full.locate,resolve,get,zero,Value.kind,
    Kind.row,empty,guard,show (failure : Option Unit) = none by rfl] at lent

theorem preconditions [Meaning] (desc : (point i j).Describes p entry s) :
    Clauses p builtin s args := by
  intro op is _
  change some HeapOp.SliceSwap = some op at is
  cases is
  refine ⟨⟨_,_,_,record,rfl⟩,?_⟩
  intro vs looks back m c lent asked
  obtain ⟨init,_,ρ,holds,_⟩ := desc
  obtain ⟨a,left,leq⟩ := reads (i := 1) (t := .int i) holds init rfl
  obtain ⟨b,right,req⟩ := reads (i := 2) (t := .int j) holds init rfl
  have al : i = a := by simp [Image.int] at leq; omega
  have br : j = b := by simp [Image.int] at req; omega
  subst a b
  obtain ⟨d,v,decl,zero,_,seen⟩ := holds.sim 0 contents rfl
  have shape := slotHas holds.shape zero decl
  cases decl
  change Static.Has p true (.Slice byte) v at shape
  cases shape with
  | gap => exact (impossible zero lent).elim
  | @slice _ raw _ _ =>
    have len : s.locals.length = 3 := by
      have eq := (Bool.and_eq_true_iff.mp holds.shape).1
      exact beq_iff_eq.mp eq
    have slots := actual zero (slot left) (slot right) len
    have same := closedLoan slots lent
    subst vs
    obtain ⟨ds,img,count,_⟩ := seesNode (l := .list) rfl seen
    have wi := holds.facts (within i) (by simp [point])
    have wj := holds.facts (within j) (by simp [point])
    simp only [within,Term.holdsLt,Term.valInt,Term.valLen,img,Image.numInt,Image.childrenNode,count] at wi wj
    have go : request .SliceSwap [.node .array raw,size i,size j] = some (.sliceSwap raw i j) := by
      simp [request,size,number,word]
    rw [go] at asked
    cases asked
    change i < raw.length ∧ j < raw.length ∧ True
    exact ⟨by omega,by omega,trivial⟩

theorem valid [Meaning] (i j : Nat) : Point.Valid (point i j) p := by
  refine ⟨entry,builtin,rfl,rfl,rfl,?_,fun _ desc => preconditions desc⟩
  simp [point]

#print axioms record
#print axioms accepted
#print axioms preconditions
#print axioms valid

end Published
end Makoto.S1.Raw.Full.Calls.Separation.Generic
