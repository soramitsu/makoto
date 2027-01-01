import HostHeapIndexGuardEntry

/-! Guard an allocation-bearing loan with the length of the actual row.
    Neither its length nor its position in the enclosing value need be
    known at the time of the scan. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def away (q : Schema.Place) (l : Nat) :=
  q.localId != l && !Static.mentions l q.proj

def Width (s : Store) (q : Schema.Place) (n : Nat) :=
  ∃ w, rowAt s q = some w ∧ w.hi - w.lo = n

variable {s t : Store} {p : Schema.Program} {f : Func} {st u : Static.St}
    {src dst len n : Nat} {q : Schema.Place} {v : Full.Value}

theorem Width.stays (size : Width s q n) (slot : s.replace dst v = some t)
    (free : away q dst = true) : Width t q n := by
  simp only [away,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at free
  obtain ⟨w,found,rfl⟩ := size
  obtain ⟨w',there,_,_,_,lo,hi,_⟩ := Calls.rowCarry (W := fun _ => False) found
    ((Static.slotNe slot free.1).trans (rowed found).1) (Static.agreeAll slot free.2)
    (fun _ _ => rfl) (by rintro ⟨_,no,_⟩;exact no)
  exact ⟨w',there,by rw [hi,lo]⟩

theorem measured (names : Valid s) (m : Static.Models p f st s)
    (op : Static.atomic p f st (.Let len (.Len q)) = some u) (free : away q len = true) :
    ∃ t, ∃ n : Nat, Full.perform f s (.Let len (.Len q)) = .ok {data := t} ∧ Valid t ∧
      t.locals[len]? = some (number n .Usize) ∧ Width t q n := by
  simp only [Static.atomic,Static.rvalue,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at op
  obtain ⟨_,_,_,⟨_,types,_,n,shape,_,⟨safe,small,eq⟩,rfl⟩,bound⟩ := op
  obtain ⟨_,w,win⟩ := Static.windowed m types shape
    (Static.readyReaches safe) fun _ _ _ _ at' go => Static.readyFull m safe at' go
  have range : w.hi - w.lo < 2^64 := by
    cases n with
    | none => exact win.small rfl
    | some k => rw [win.size k rfl]; simpa using small
  have good : Static.Has p false (.Int .Usize) (number (w.hi - w.lo : Nat) .Usize) := by
    apply Static.Has.number
    simp [Data.inRange,Data.signed,Data.bits]
    omega
  rw [eq] at bound
  obtain ⟨t,slot,store,_,_⟩ := Static.entered' m bound good
  have size : Width s q (w.hi - w.lo) := ⟨w,win.found,rfl⟩
  refine ⟨t,_,?_,assignEvery names (by simp [number,Full.Value.every,label]) store,
    Static.slotEq slot,size.stays slot free⟩
  simp only [Full.perform,Full.compute,win.found,store,must,bind,Except.bind,pure,Except.pure]

def compareAt (dst src len : Nat) : StmtKind :=
  .Let dst (.Binary .Lt (.Copy src) (.Copy len))

theorem compared (names : Valid s) (m : Static.Models p f st s)
    (arg : Static.operand p f st (.Copy src) = some (.Int .Usize,st))
    (readLen : s.locals[len]? = some (number n .Usize)) (size : Width s q n)
    (free : away q dst = true) (ne : src ≠ dst)
    (bound : Static.bind p f st dst .Bool = some u) :
    ∃ t i, Full.perform f s (compareAt dst src len) = .ok {data := t} ∧ Valid t ∧
      t.locals[src]? = some (number i .Usize) ∧ 0 ≤ i ∧
      t.locals[dst]? = some (Full.bit (decide (i < n))) ∧ Width t q n := by
  obtain ⟨v,r,read,good,_⟩ := Static.operandOk m arg
  obtain ⟨i,rfl,range⟩ := Static.isNumber good
  have same : s = r ∧ s.locals[src]? = some (number i .Usize) := by
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨_,found,_,_,rfl,rfl⟩ := read
    cases atSrc : s.locals[src]? with
    | none => simp [load,locate,atSrc] at found
    | some v =>
      simp [load,locate,atSrc,resolve,Full.get,guard] at found
      split at found <;> first | contradiction | exact ⟨rfl,found⟩
  obtain ⟨rfl,atSrc⟩ := same
  have nonneg : 0 ≤ i := by
    simp [Data.inRange,Data.signed,Data.bits] at range
    exact range.1
  have typed : Static.Has p false .Bool (Full.bit (decide (i < n))) := .bit
  obtain ⟨t,repl,wrote,_,_⟩ := Static.entered' m bound typed
  refine ⟨t,i,?_,assignEvery names (by simp [Full.bit,Full.Value.every,label]) wrote,
    (Static.slotNe repl ne).trans atSrc,nonneg,Static.slotEq repl,size.stays repl free⟩
  have result : Full.binary .Lt (number i .Usize) (number n .Usize) =
      .ok (Full.bit (decide (i < n))) := by
    simp [Full.binary,number,ordered,require,shifts,bind,Except.bind,pure,Except.pure]
  have right : readOperand s (.Copy len) = some (number n .Usize,s) := by
    simp [readOperand,load,locate,readLen,resolve,Full.get,number,Full.Value.owners,
      Kind.owns,Full.Value.live,Full.Value.every,filled,guard]
  simp only [compareAt,Full.perform,Full.compute,read,right,result,must,wrote,bind,Except.bind,
    pure,Except.pure]

#print axioms Width.stays
#print axioms measured
#print axioms compared
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
