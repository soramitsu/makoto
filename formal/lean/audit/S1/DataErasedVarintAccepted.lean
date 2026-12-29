import DataErasedVarintStop

/-! Derive canonical acceptance, value and successor position for both
    reads from the preceding write contracts and the shape proof. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] wire

structure Accepted (s : Bytes) (a b : Image) (e : Int) (x : Image) : Prop where
  canonical : Ok s a e (.bool true)
  advance : Image.int ((stop s a e (a.num+10)).num + 1) = b
  correct : Image.int (eval s a.num b.num 0) = x

theorem encoded {s : Bytes} {a b e x : Int}
    (ok : Shape s a b) (small : Minimal s a b) (room : b ≤ e)
    (size : b-a ≤ 10) (value : eval s a b 0 = x) (fits : x ≤ 18446744073709551615) :
    Accepted s (.int a) (.int b) e (.int x) := by
  refine ⟨accepts ok small room size (by omega),?_,congrArg Image.int value⟩
  simp only [Image.numInt,stopAt ok room (show b ≤ a+10 by omega)]
  simp

def readBoth (v : Nat → Term) :=
  [minimal (v 4) (.int 0) (v 3),minimal (v 10) (v 7) (v 9),
   (read0 (v 4) (.int 0) (v 3)).eq (key (v 0)),(read0 (v 10) (v 7) (v 9)).eq (v 1),
   Little.word (v 1)] ++ readContext v

theorem accepted {v : Nat → Term} {p : Program} {ρ : Valuation}
    (facts : ∀ t ∈ readBoth v, t.holds p ρ) :
    let x := fun i => (v i).val p ρ
    Accepted (x 11).children (.int 0) (x 7) (x 13).num (.int ((x 0).num*8)) ∧
    Accepted (x 11).children (x 7) (x 13) (x 13).num (x 1) := by
  simp only [readBoth,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies] at facts
  obtain ⟨readers,rest⟩ := facts
  have shape := field rest
  have one : Minimal ((v 11).val p ρ).children 0 ((v 7).val p ρ).num := by
    apply shape.toParts.shortest
    simp [holdsMinimal,readContext,context,forms,mirrors,offsets,ends] at readers rest
    grind only
  obtain ⟨_,small,first,second,good⟩ := readers
  simp only [holdsMinimal,Term.holdsEq,valRead,valKey,Term.valInt,Image.numInt] at small first second
  simp [Little.word,Little.unsigned] at good
  simp [readContext,number,context,forms,mirrors,offsets,ends,Little.add,numeric,valKeySize,valSize] at rest
  have k : ∃ j, (v 7).val p ρ = .int j := by grind only
  have n : ∃ j, (v 13).val p ρ = .int j := by grind only
  obtain ⟨k,keyAt⟩ := k
  obtain ⟨n,endAt⟩ := n
  have frame := shape.toParts.frame
  obtain ⟨⟨_,left,right,_⟩,limit,dist⟩ := shape
  rw [keyAt,endAt,Image.numInt,Image.numInt] at right dist
  rw [keyAt,Image.numInt] at one left limit frame
  dsimp only
  rw [keyAt,endAt,Image.numInt]
  constructor
  · apply encoded left one (Int.le_of_lt right.1.1.1.2) (by omega)
    · grind only [Image.numInt]
    · omega
  · have eq : (v 1).val p ρ = .int (eval ((v 11).val p ρ).children k n 0) := by
      grind only [Image.numInt]
    rw [eq]
    apply encoded right _ (Int.le_refl _) dist rfl
    · rw [eq,Image.numInt] at good; exact good.2
    · grind only [Image.numInt]

#print axioms accepted
end Makoto.S1.Raw.Full.Goal.Erased.Varint
