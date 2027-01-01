import HostHeapResidueEntry

/-! A guard is computed from a runtime usize before the branch.
    The Boolean destination must be distinct from the index used
    by the successful arm. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.IndexGuard
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def testAt (dst src : Nat) (k : String) : StmtKind :=
  .Let dst (.Binary .Lt (.Copy src) (.Const (.Int k .Usize)))

variable {s : Store} {p : Schema.Program} {f : Func} {st u : Static.St}
    {src dst : Nat} {k : String} {d : Int} {q : Bool}

theorem compared (names : Valid s) (m : Static.Models p f st s)
    (arg : Static.operand p f st (.Copy src) = some (.Int .Usize,st))
    (val : Full.constant (.Int k .Usize) = some (number d .Usize))
    (ne : src ≠ dst) (bound : Static.bind p f st dst .Bool = some u) :
    ∃ t i, Full.perform f s (testAt dst src k) = .ok {data := t} ∧ Valid t ∧
      t.locals[src]? = some (number i .Usize) ∧ 0 ≤ i ∧
      t.locals[dst]? = some (Full.bit (decide (i < d))) := by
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
  have typed : Static.Has p false .Bool (Full.bit (decide (i < d))) := .bit
  obtain ⟨t,repl,wrote,_,_⟩ := Static.entered' m bound typed
  refine ⟨t,i,?_,assignEvery names (by simp [Full.bit,Full.Value.every,label]) wrote,
    (Static.slotNe repl ne).trans atSrc,nonneg,Static.slotEq repl⟩
  have result : Full.binary .Lt (number i .Usize) (number d .Usize) =
      .ok (Full.bit (decide (i < d))) := by
    simp [Full.binary,number,ordered,require,shifts,bind,Except.bind,pure,Except.pure]
  have right : readOperand s (.Const (.Int k .Usize)) = some (number d .Usize,s) := by
    simp [readOperand,val]
  simp only [testAt,Full.perform,Full.compute,read,right,result,must,wrote,bind,Except.bind,
    pure,Except.pure]

theorem selected {obs : Obs} {j : Job obs} {mem : Memory obs} {yes no : Block}
    (ready : Ready j st mem)
    (guarded : Calls.gentle j.f (.If (.Copy dst) yes no) = true)
    (slot : mem.host.calls.live.store.locals[dst]? = some (Full.bit q)) :
    HostReserve.perform j.oracle j.p mem (.If (.Copy dst) yes no) =
      .ok {data := mem,advice := {condition := q}} := by
  have read : readOperand mem.host.calls.live.store (.Copy dst) =
      some (Full.bit q,mem.host.calls.live.store) := by
    simp [readOperand,load,locate,slot,resolve,Full.get,Full.bit,Full.Value.owners,
      Kind.owns,Full.Value.live,Full.Value.every,filled,guard]
  have free : ((Calls.touched (.If (.Copy dst) yes no)).all
      fun l => !mem.host.calls.live.views.contains l) = true := by
    rw [ready.frame.shared]
    exact (Bool.and_eq_true_iff.mp guarded).1
  change HostBox.ordinary mem (Machine.ordinary mem.host
    (Calls.perform j.p mem.host.calls (.If (.Copy dst) yes no))) = _
  simp only [Calls.perform,ready.frame.active,free,Calls.inside,Full.perform,Full.branch,read]
  rfl

#print axioms compared
#print axioms selected
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.IndexGuard
