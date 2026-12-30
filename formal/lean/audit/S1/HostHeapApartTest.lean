import HostHeapApartInvoke

/-! Discharge every separation duty of a direct call from the checked
    comparison. The guarded pair may occur in either argument order. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def distinguishes (op : BinOp) := decide (op = .Ne ∨ op = .Lt ∨ op = .Gt)

def covered (i j : Nat) : Calls.Claim → Bool
  | .differ x y => decide ((i = x ∧ j = y) ∨ (i = y ∧ j = x))
  | _ => false

def guardAt (op : BinOp) (dst i j : Nat) :=
  StmtKind.Let dst (.Binary op (.Copy i) (.Copy j))

variable {s : Store} {p : Schema.Program} {f : Func} {st u : Static.St}
    {i j dst : Nat} {op : BinOp} {args : List Arg}

theorem disjoint (needs : (Calls.duties args).all (covered i j) = true)
    (different : s.nat i ≠ s.nat j) : Calls.Disjoint s args := by
  intro claim mem
  have ok := List.all_eq_true.mp needs claim mem
  cases claim <;> try contradiction
  simp only [covered,decide_eq_true_eq] at ok
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact different
  · exact Ne.symm different

private theorem copied (m : Static.Models p f st s)
    (ok : Static.operand p f st (.Copy i) = some (.Int .Usize,st)) :
    ∃ k : Nat, readOperand s (.Copy i) = some (number k .Usize,s) ∧
      s.locals[i]? = some (number k .Usize) := by
  obtain ⟨v,r,read,good,_⟩ := Static.operandOk m ok
  obtain ⟨a,rfl,range⟩ := Static.isNumber good
  have nonneg : 0 ≤ a := by
    simp [Data.inRange,Data.signed,Data.bits] at range
    exact range.1
  refine ⟨a.toNat,?_⟩
  rw [Int.toNat_of_nonneg nonneg]
  have data := read
  simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at data
  obtain ⟨_,found,_,_,rfl,rfl⟩ := data
  refine ⟨read,?_⟩
  cases atSrc : s.locals[i]? with
  | none => simp [load,locate,atSrc] at found
  | some v =>
    simp [load,locate,atSrc,resolve,Full.get,guard] at found
    split at found <;> first | contradiction | exact found

private theorem test (ok : distinguishes op = true) (x y : Nat) :
    ∃ b, Full.binary op (number x .Usize) (number y .Usize) = .ok (Full.bit b) ∧
      (b = true → x ≠ y) := by
  simp only [distinguishes,decide_eq_true_eq] at ok
  rcases ok with rfl | rfl | rfl
  · refine ⟨!(decide (x = y)),?_,by simp⟩
    simp [Full.binary,number,kin,Full.Value.kind,Full.same,Full.sameAll,require,
      Full.Value.owners,Kind.owns,Int.ofNat_inj,bind,Except.bind,pure,Except.pure]
  · refine ⟨decide (x < y),?_,by simp;omega⟩
    simp [Full.binary,number,ordered,require,shifts,bind,Except.bind,pure,Except.pure]
  · refine ⟨decide (x > y),?_,by simp;omega⟩
    simp [Full.binary,number,ordered,require,shifts,bind,Except.bind,pure,Except.pure]

theorem tested (names : Valid s) (m : Static.Models p f st s)
    (left : Static.operand p f st (.Copy i) = some (.Int .Usize,st))
    (right : Static.operand p f st (.Copy j) = some (.Int .Usize,st))
    (ne : i ≠ dst) (ne' : j ≠ dst) (ok : distinguishes op = true)
    (bound : Static.bind p f st dst .Bool = some u) :
    ∃ t b, Full.perform f s (guardAt op dst i j) = .ok {data := t} ∧ Valid t ∧
      t.locals[dst]? = some (Full.bit b) ∧ (b = true → t.nat i ≠ t.nat j) := by
  obtain ⟨x,read,ix⟩ := copied m left
  obtain ⟨y,read',jy⟩ := copied m right
  obtain ⟨b,ran,separate⟩ := test ok x y
  have good : Static.Has p false .Bool (Full.bit b) := .bit
  obtain ⟨t,repl,wrote,_,_⟩ := Static.entered' m bound good
  refine ⟨t,b,?_,assignEvery names (by simp [Full.bit,Full.Value.every,label]) wrote,
    Static.slotEq repl,?_⟩
  · simp only [guardAt,Full.perform,Full.compute,read,read',ran,must,wrote,bind,Except.bind,
      pure,Except.pure]
  · intro yes
    simpa [Store.nat,Static.slotNe repl ne,Static.slotNe repl ne',ix,jy,number,guard] using separate yes

#print axioms disjoint
#print axioms tested
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
