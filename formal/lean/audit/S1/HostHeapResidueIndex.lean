import HostHeapFieldSafety

/-! The checked remainder is calculated on an arbitrary current usize.
    Its value, copied from the actual destination, is the index for a
    subsequent allocation-bearing projected loan. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def reduceAt (dst src : Nat) (k : String) : StmtKind :=
  .Let dst (.Binary .Rem (.Copy src) (.Const (.Int k .Usize)))

def measureAt (dst src : Nat) (q : Schema.Place) : StmtKind :=
  .BoundsCheck dst (.Copy src) q

def width (p : Schema.Program) (f : Func) (st : Static.St) (q : Schema.Place) : Option Nat := do
  let ty ← Static.spot p f st q
  let (_,n) ← Static.row p ty
  n

variable {s : Store} {p : Schema.Program} {f : Func} {st u : Static.St}
    {src dst len : Nat} {k : String} {q : Schema.Place} {i d : Int}

theorem reduced (names : Valid s) (m : Static.Models p f st s)
    (arg : Static.operand p f st (.Copy src) = some (.Int .Usize,st))
    (val : Full.constant (.Int k .Usize) = some (number d .Usize))
    (pos : 0 < d) (small : d < 2^64)
    (bound : Static.bind p f st dst (.Int .Usize) = some u) :
    ∃ t i, Full.perform f s (reduceAt dst src k) = .ok {data := t} ∧ Valid t ∧
      t.locals[dst]? = some (number i .Usize) ∧ 0 ≤ i ∧ i < d := by
  obtain ⟨v,r,read,good,_⟩ := Static.operandOk m arg
  obtain ⟨x,rfl,range⟩ := Static.isNumber good
  have same : s = r := by
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    exact read.choose_spec.2.choose_spec.2.2
  subst r
  have nonneg : 0 ≤ x := by
    simp [Data.inRange,Data.signed,Data.bits] at range
    exact range.1
  have lo := Int.tmod_nonneg d nonneg
  have hi : x.tmod d < d := by
    rw [Int.tmod_eq_emod_of_nonneg nonneg]
    exact Int.emod_lt_of_pos _ pos
  have fit : Data.inRange .Usize (x.tmod d) = true := by
    simp [Data.inRange,Data.signed,Data.bits]
    omega
  obtain ⟨t,repl,wrote,_,_⟩ := Static.entered' m bound (.number fit)
  refine ⟨t,_,?_,assignEvery names (by simp [Full.Value.every,label]) wrote,
    Static.slotEq repl,lo,hi⟩
  have result : Full.binary .Rem (number x .Usize) (number d .Usize) =
      .ok (number (x.tmod d) .Usize) := by
    simp [Full.binary,number,ordered,require,shifts,arith,divided,lowest,Data.signed,
      Int.ne_of_gt pos,bind,Except.bind,pure,Except.pure]
  have right : readOperand s (.Const (.Int k .Usize)) = some (number d .Usize,s) := by
    simp [readOperand,val]
  change Full.assign s ⟨dst,[]⟩ (number (x.tmod d) .Usize) = _ at wrote
  simp only [reduceAt,Full.perform,Full.compute,read,right,result,must,wrote,bind,Except.bind,pure,
    Except.pure]

theorem measured (names : Valid s) (m : Static.Models p f st s)
    (ok : Static.atomic p f st (measureAt dst src q) = some u)
    (get : s.locals[src]? = some (number i .Usize))
    (size : width p f st q = some len) (lo : 0 ≤ i) (hi : i < len) :
    ∃ t, Full.perform f s (measureAt dst src q) = .ok {data := t} ∧ Valid t := by
  simp only [measureAt,Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨t,b,first,a,types,e,n,shape,_,⟨temp,rfl,safe,_,_⟩,_,bound,rfl⟩ := ok
  have read : readOperand s (.Copy src) = some (number i .Usize,s) := by
    simp [readOperand,load,locate,get,resolve,Full.get,number,Full.Value.owners,
      Kind.owns,Full.Value.live,Full.Value.every,filled,guard]
  have same : st = b := by
    simp only [Static.operand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at first
    exact first.choose_spec.2.choose_spec.2.2
  subst b
  obtain ⟨_,w,win⟩ := Static.windowed m types shape
    (Static.readyReaches safe) fun _ _ _ _ at' go => Static.readyFull m safe at' go
  have extent : n = some len := by simpa [width,types,shape] using size
  have inside : 0 ≤ i ∧ i < (w.hi-w.lo : Nat) := by
    rw [win.size len extent]
    exact ⟨lo,hi⟩
  obtain ⟨_,_,raw,good,_⟩ := Static.operandOk m first
  rw [read] at raw
  cases raw
  obtain ⟨t',_,stored,_,_⟩ := Static.entered' m bound good
  unfold number at stored
  refine ⟨{t' with tickets := records q w [(dst,i.toNat)] ++ t'.tickets},?_,?_⟩
  · simp only [measureAt,Full.perform,temp,read,win.found,stored,number,require,must,
      ite_true,bind,Except.bind]
    simp [inside.1,inside.2,pure,Except.pure]
  · have one : (number i .Usize).every label = true := by simp [Full.Value.every,label,number]
    exact assignEvery (t := t') names one stored

#print axioms reduced
#print axioms measured
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
