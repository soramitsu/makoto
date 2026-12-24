import BorrowCertReplay
import BorrowClaims

/-! Regenerate the nonconstant direct counterexamples for the three dispatch
and aliasing leaves. For each, failure under the original quantified
premises would make every row in one accepted branch nonnegative. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open NativeProof EvidenceReplay FieldSlice

def fieldValues (p : MakotoPkg.m_main.T_Pair) (a b c d e : Int) : Values where
  field key := if key = Bounds.left then p.f_left.f_bytes
    else if key = Bounds.right then p.f_right.f_bytes else []
  binder
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => d
    | 5 => e
    | _ => 0

def overlap : List Row :=
  Bounds.r (-1) 0 1 (-1) 0 0 :: Bounds.r 0 (-1) 0 1 0 0 :: Bounds.common

def fan : Leaf := ⟨.direct, true, 5, [overlap]⟩

private theorem overlapRows {v : Values} (holds : Holds v Bounds.hypotheses)
    (lo : v.binder 1 ≤ v.binder 3) (hi : v.binder 3 < v.binder 2) :
    Passes (Bounds.cols v) overlap := by
  intro r member
  rcases List.mem_cons.mp member with rfl | rest
  · change 0 ≤ -1 + (0 * v.binder 1 + (1 * v.binder 2 + (-1 * v.binder 3 +
      (0 * v.binder 4 + (0 * v.binder 5 + 0)))))
    omega
  rcases List.mem_cons.mp rest with rfl | last
  · change 0 ≤ 0 + (-1 * v.binder 1 + (0 * v.binder 2 + (1 * v.binder 3 +
      (0 * v.binder 4 + (0 * v.binder 5 + 0)))))
    omega
  exact Bounds.premiseRows holds r last

theorem fanDisjoint {e : Expected} {b : Bytes} (ok : replay fan e b = some ()) :
    Claims.goal8 := by
  intro p a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  let v := fieldValues p a b c d e
  have holds : Holds v Bounds.hypotheses :=
    ⟨⟨⟨⟨h1.1.1.1,trivial⟩,trivial⟩,⟨⟨h1.2.1.1,trivial⟩,trivial⟩⟩,
      h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,trivial⟩
  apply Classical.byContradiction
  intro collision
  have lo : a ≤ c := Int.le_of_not_gt (fun lt => collision (.inl lt))
  have hi : c < b := Int.lt_of_not_ge (fun ge => collision (.inr ge))
  exact refutes ok (Bounds.cols v) rfl overlap (.head _) (overlapRows holds lo hi)

theorem firstSlice {e : Expected} {b : Bytes} (ok : Receipt.replay false kernel e b = some ()) :
    Claims.goal9 := by
  intro p a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  let v := fieldValues p a b c d e
  have holds : Holds v Bounds.hypotheses :=
    ⟨⟨⟨⟨h1.1.1.1,trivial⟩,trivial⟩,⟨⟨h1.2.1.1,trivial⟩,trivial⟩⟩,
      h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,trivial⟩
  exact Receipt.checked ok v holds

theorem secondSlice {e : Expected} {b : Bytes} (ok : Receipt.replay true kernel e b = some ()) :
    Claims.goal10 := by
  intro p a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  let v := fieldValues p a b c d e
  have holds : Holds v Bounds.hypotheses :=
    ⟨⟨⟨⟨h1.1.1.1,trivial⟩,trivial⟩,⟨⟨h1.2.1.1,trivial⟩,trivial⟩⟩,
      h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,trivial⟩
  exact Receipt.checked ok v holds

private def r2 (k x y : Int) : Row
  | 0 => k
  | 1 => x
  | 2 => y
  | _ => 0

private def r3 (k x y z : Int) : Row
  | 0 => k
  | 1 => x
  | 2 => y
  | 3 => z
  | _ => 0

private theorem eval2 (k x y a b : Int) :
    value (r2 k x y) [a,b] = k + (x*a + (y*b + 0)) := rfl

private theorem eval3 (k x y z a b c : Int) :
    value (r3 k x y z) [a,b,c] = k + (x*a + (y*b + (z*c + 0))) := rfl

def dispatchPremises := [r2 0 1 0,r2 1 0 (-1),r2 (-1) 0 1,
  r2 18446744073709551615 0 (-1),r2 0 0 1,r2 (-1) 1 (-1)]

def emptyRows := r2 0 (-1) 0 :: dispatchPremises

def twoPremises := [r3 0 1 0 0,r3 1 0 (-1) 0,
  r3 (-1) 0 1 0,r3 18446744073709551615 0 (-1) 0,r3 0 0 1 0,r3 (-1) 1 (-1) 0,
  r3 0 0 0 (-1),r3 0 0 0 1,r3 18446744073709551615 0 0 (-1),r3 (-1) 1 0 (-1)]

def sameRows := r3 0 0 (-1) 1 :: r3 0 0 1 (-1) :: twoPremises

def empty : Leaf := ⟨.direct,true,2,[emptyRows]⟩
def same : Leaf := ⟨.direct,true,3,[sameRows]⟩

theorem dispatchBound {e : Expected} {b : Bytes} (ok : replay empty e b = some ()) :
    Claims.goal15 := by
  intro p a _ fixed bounded legal
  have length : 0 ≤ Makoto.Seq.len p := by simp [Makoto.Seq.len]
  have initial : Passes [Makoto.Seq.len p,a] dispatchPremises := by
    simp [Passes,dispatchPremises,eval2]
    repeat' first | constructor | omega
  apply Classical.byContradiction
  intro bad
  apply refutes ok [Makoto.Seq.len p,a] rfl emptyRows (.head _)
  intro row member
  rcases List.mem_cons.mp member with rfl | remaining
  · clear fixed bounded legal initial
    rw [eval2]
    omega
  exact initial row remaining

theorem dispatchDisjoint {e : Expected} {b : Bytes} (ok : replay same e b = some ()) :
    Claims.goal16 := by
  intro p a b _ first aBound aOk second bBound bOk
  have length : 0 ≤ Makoto.Seq.len p := by simp [Makoto.Seq.len]
  have initial : Passes [Makoto.Seq.len p,a,b] twoPremises := by
    simp [Passes,twoPremises,eval3]
    repeat' first | constructor | omega
  intro alias
  apply refutes ok [Makoto.Seq.len p,a,b] rfl sameRows (.head _)
  intro row member
  clear first aBound aOk second bBound bOk
  rcases List.mem_cons.mp member with rfl | remaining
  · rw [eval3]
    omega
  rcases List.mem_cons.mp remaining with rfl | rest
  · rw [eval3]
    omega
  exact initial row rest

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
