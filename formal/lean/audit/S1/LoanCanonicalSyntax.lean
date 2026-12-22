import LoanCanonicalCode

/-! Emit a witness in the actual Schema.Stmt syntax for each block.
Sites and annotations are irrelevant to the operational reader. The
separate release theorem checks unmodified compiler output. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

abbrev Raw := List Schema.Stmt

def call : Schema.Stmt := probe (.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [])
def test (dst arg : Nat) : Schema.Stmt :=
  probe (.Let dst (.Binary .Gt (.Copy arg) (.Const (.Int "0" .U8))))

def loopStmt (i : Nat) : Schema.Stmt :=
  probe (.While [test i 0] (.Copy i) [] []
    [test (i+1) 2, probe (.If (.Copy (i+1)) [call,probe (.Break 0)] [probe (.Continue 1)])] false)

def statements : Fragment → Nat → Raw
  | .skip,_ => []
  | .dispatch,_ => [call]
  | .resume,_ => [probe (.Continue 0)]
  | .innerLoop,i => [loopStmt i]
  | .seq a b,i => statements a i ++ statements b (i + width a)
  | .choose a b,i => [test i 2,probe (.If (.Copy i) (statements a (i+1))
      (statements b (i+1 + width a)))]

def update : Raw :=
  [probe (.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨1,[]⟩] []),
   probe (.Assign ⟨2,[]⟩ (.Copy 5)),
   probe (.Let 6 (.Binary .Add (.Copy 3) (.Const (.Int "1" .U16)))),
   probe (.Assign ⟨3,[]⟩ (.Copy 6))]

def source (f : Fragment) : Raw :=
  [call,probe (.Let 2 (.Use (.Copy 0))),probe (.Let 3 (.Use (.Const (.Int "0" .U16)))),
   probe (.While [test 4 2] (.Copy 4) [] [] (update ++ statements f 7) false),
   call,probe (.Return (some (.Copy 3)))]

def depth : Fragment → Nat
  | .skip => 0
  | .dispatch | .resume => 1
  | .innerLoop => 5
  | .seq a b => depth a + depth b
  | .choose a b => 2 + max (depth a) (depth b)

theorem consume (f : Fragment) (i : Nat) (tail : Raw) (out : Code)
    (n fuel : Nat) (enough : depth f + n ≤ fuel)
    (rest : ∀ m, n ≤ m → read m 1 tail = some out) :
    read fuel 1 (statements f i ++ tail) = some (lower f i out) := by
  induction f generalizing i tail out n fuel with
  | skip =>
    simp only [depth] at enough
    exact rest fuel (by omega)
  | dispatch =>
    simp only [depth] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have h := rest fuel (by omega)
      simp only [statements,List.cons_append,List.nil_append,read,h,lower]
      rfl
  | resume =>
    simp only [depth] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have h := rest fuel (by omega)
      simp only [statements,List.cons_append,List.nil_append,read,h,lower]
      rfl
  | innerLoop =>
    simp only [depth] at enough
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show 5 ≤ fuel by omega)
    rw [Nat.add_comm] at eq
    subst fuel
    have h := rest (m+4) (by omega)
    simp only [statements,List.cons_append,List.nil_append,read,h,lower]
    cases m <;> rfl
  | seq a b ha hb =>
    simp only [depth] at enough
    simp only [statements,List.append_assoc,lower]
    apply ha _ _ _ (depth b + n) _ (by omega)
    exact fun m h => hb _ _ _ n m h rest
  | choose a b ha hb =>
    simp only [depth] at enough
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ fuel by omega)
    rw [Nat.add_comm] at eq
    subst fuel
    have h := rest m (by omega)
    have yes := ha (i+1) [] .skip 0 m (by omega) (by intro z _; cases z <;> rfl)
    have no := hb (i+1+width a) [] .skip 0 m (by omega) (by intro z _; cases z <;> rfl)
    rw [List.append_nil] at yes no
    simp only [statements,List.cons_append,List.nil_append,read,h,lower,probe,
      bind,Option.bind_some,yes,no]
    rfl

theorem block (f : Fragment) (m : Nat) (ok : depth f ≤ m) :
    read m 1 (statements f 7) = some (lower f 7 .skip) := by
  simpa only [List.append_nil] using consume f 7 [] .skip 0 m (by omega)
    (by intro n _; cases n <;> rfl)

theorem decoded (f : Fragment) (m : Nat) (ok : depth f ≤ m) :
    read (m+8) 0 (source f) = some (counter f) := by
  have h := block f m ok
  simp only [source,update,List.cons_append,List.nil_append,read,probe,bind,Option.bind_some,h]
  rfl

#print axioms consume
#print axioms decoded
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
