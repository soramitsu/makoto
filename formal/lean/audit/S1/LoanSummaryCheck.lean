import LoanSummaryRelay

/-! Keep static evidence separate from the contract proof. The shape
equalities hold for arbitrary tickets and are checked by reduction from
each released Core. Concrete acceptance then uses each released file in
the right position, on the original hypotheses and scope. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary.Check
open Sequence Sequence.Demo Lengths Lengths.Merged
set_option autoImplicit false
set_option maxHeartbeats 5000000

def test (p : Schema.Program) (k : Nat) (b : Batch) (i : Nat) : Bool :=
  ((atIndex k).lookup i).all fun f => p.fns[i]?.any fun fn =>
    Calls.sites (atIndex k).types f (oracle b i) (scope fn) ((atIndex k).code i)

def six (b : Batch) : Bool :=
  ((b.g4.check "main::fan#s0.bounds.2" "x0_p" layout4 limit4).isSome &&
    ((b.g5.check "main::fan#s1.bounds.1" "x0_p" layout5 limit5).isSome &&
      ((b.g7.check "main::fan#s2.bounds.2" "x0_p" layout7 limit7).isSome && true))) && true

def seven (k : Nat) (b : Batch) : Bool :=
  true && ((true && (true && ((b.g11.check "main::relay#s3.bounds.1" "x2_p"
    layout11 limit11).isSome && (true && (true && true))))) &&
    ((b.g12.check "main::relay#s7.bounds.1" "x4_p" layout12 ⟨k,true⟩).isSome &&
      ((b.g13.check "main::relay#s8.bounds.1" "x4_p" layout13 limit13).isSome &&
        (true && (true && true)))))

def eight (b : Batch) : Bool :=
  ((b.g14.check "main::dispatch#s0.bounds.1" "x0_p" layout14 limit14).isSome &&
    (true && true)) && true

structure Shape (p : Schema.Program) (k : Nat) : Prop where
  helper : (fun b => test p k b 5) = (fun _ => true)
  fan : (fun b => test p k b 6) = six
  relay : (fun b => test p k b 7) = seven k
  dispatch : (fun b => test p k b 8) = eight
  main : (fun b => test p k b 9) = (fun _ => true)

structure Valid (k : Nat) (b : Batch) : Prop where
  four : b.g4.check "main::fan#s0.bounds.2" "x0_p" layout4 limit4 = some ()
  five : b.g5.check "main::fan#s1.bounds.1" "x0_p" layout5 limit5 = some ()
  seven : b.g7.check "main::fan#s2.bounds.2" "x0_p" layout7 limit7 = some ()
  eleven : b.g11.check "main::relay#s3.bounds.1" "x2_p" layout11 limit11 = some ()
  twelve : b.g12.check "main::relay#s7.bounds.1" "x4_p" layout12 ⟨k,true⟩ = some ()
  thirteen : b.g13.check "main::relay#s8.bounds.1" "x4_p" layout13 limit13 = some ()
  fourteen : b.g14.check "main::dispatch#s0.bounds.1" "x0_p" layout14 limit14 = some ()

theorem certified {p : Schema.Program} {k : Nat} {b : Batch}
    (shape : Shape p k) (checked : Valid k b) :
    Calls.Certified p (atIndex k) (oracle b) := by
  intro i f lookup
  have tested : test p k b i = true := by
    match i with
    | 5 => exact congrFun shape.helper b
    | 6 =>
      rw [congrFun shape.fan b,six,checked.four,checked.five,checked.seven]
      rfl
    | 7 =>
      rw [congrFun shape.relay b,seven,checked.eleven,checked.twelve,checked.thirteen]
      rfl
    | 8 =>
      rw [congrFun shape.dispatch b,eight,checked.fourteen]
      rfl
    | 9 => exact congrFun shape.main b
    | 0 | 1 | 2 | 3 | 4 | _+10 => contradiction
  rw [test,lookup] at tested
  cases seen : p.fns[i]? with
  | none => rw [seen] at tested; contradiction
  | some source => rw [seen] at tested; exact ⟨_,rfl,tested⟩

end Makoto.S1.Loans.Nested.Borrow.Summary.Check
