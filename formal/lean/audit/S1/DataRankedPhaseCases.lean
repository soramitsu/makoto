import DataRankedPhaseScan

/-! The first predicate forwards its unchanged argument. The second
    may return to the first only below an established positive guard.
    No plan for the strict scanner can justify this pair of edges. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Cases

def sp : Span := ⟨0,0,0⟩
def x : Spec := ⟨.Local 0,.MathInt,sp⟩
def lit (d : String) : Spec := ⟨.Int d,.MathInt,sp⟩
def prop (k : SpecKind) : Spec := ⟨k,.Bool,sp⟩
def sub (d : String) : Spec := ⟨.Binary .Sub x (lit d),.MathInt,sp⟩
def call (j : Nat) (a : Spec) : Spec := prop (.Call j [a])
def decl (name : String) (body : Spec) : SpecFn :=
  ⟨⟨"phase",name⟩,[0],[⟨.Source "x" 0,.MathInt,false,false,sp⟩],
    .Bool,[],[],body,false,false,false,sp⟩
def first (j : Nat) : SpecFn := decl "first" (prop (.Not (call j x)))
def second (op : SpecBinOp) (d : String) : SpecFn :=
  decl "second" (prop (.If (prop (.Binary op x (lit "0"))) (call 0 (sub d)) (prop (.Bool true))))
def group (j : Nat) (op : SpecBinOp) (d : String) : Program :=
  ⟨"phase",["main"],[],[],[first j,second op d],[],[],[],none⟩
def schedule : Schedule := ⟨⟨fun _ => 0,fun _ => 0⟩,fun i => if i = 0 then 1 else 0⟩
def good := group 1 .Gt "1"

@[cbv_eval] theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
@[cbv_eval] theorem negative : "-1".toInt? = some (-1) := by cbv

theorem admitted : check good schedule 2 = true := by cbv

theorem equations : Follows good (model good (order good schedule)) := (interpreted admitted).1

theorem incompatible (u : Plan) : recognized good u = false := by
  cases h : recognized good u with
  | false => rfl
  | true =>
    have a := List.all_eq_true.mp h (first 1,0)
      (List.mem_zipIdx_iff_getElem?.mpr (by rfl))
    have b := List.all_eq_true.mp h (second .Gt "1",1)
      (List.mem_zipIdx_iff_getElem?.mpr (by rfl))
    simp only [scan,Facts.start,first,second,decl,prop,call,visit,Bool.false_and,Bool.or_false,
      Bool.and_eq_true,Bool.or_eq_true,prior,decide_eq_true_eq,descends,beq_iff_eq] at a b
    have lt := a.2.2
    rcases b.1.2.2 with smaller | ⟨_,same,_⟩
    · exact False.elim (Nat.lt_asymm lt smaller.2)
    · exact False.elim (Nat.ne_of_lt lt same.symm)

def cycle : Program := {good with specFns := [first 1,decl "second" (call 0 x)]}

theorem impossible (m : Meaning) : ¬ Follows cycle m := by
  intro h
  have a := (h 0 (first 1) [.unit] (by rfl)).2
  have b := (h 1 (decl "second" (call 0 x)) [.unit] (by rfl)).2
  simp only [first,decl,prop,call,mean,means,x,judgedYes,show isBool cycle .Bool = true from rfl,
    if_true] at a b
  change @Meaning.truth m 0 [.unit] ↔ ¬ @Meaning.truth m 1 [.unit] at a
  change @Meaning.truth m 1 [.unit] ↔ @Meaning.truth m 0 [.unit] at b
  exact iff_not_self (a.trans (not_congr b))

theorem noCertificate (u : Schedule) (n : Nat) : check cycle u n = false := by
  cases h : check cycle u n with
  | false => rfl
  | true => exact False.elim (impossible _ (interpreted h).1)

theorem refused :
    check good schedule 1 = false ∧
    check good {schedule with phase := fun _ => 0} 2 = false ∧
    check good {schedule with phase := id} 2 = false ∧
    check good {schedule with plan := {schedule.plan with key := fun _ => 1}} 2 = false ∧
    check (group 1 .Gt "0") schedule 2 = false ∧
    check (group 1 .Gt "-1") schedule 2 = false ∧
    check (group 1 .Ge "1") schedule 2 = false ∧
    check (group 2 .Gt "1") schedule 2 = false := by cbv

#print axioms admitted
#print axioms equations
#print axioms incompatible
#print axioms impossible
#print axioms noCertificate
#print axioms refused
end Cases
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
