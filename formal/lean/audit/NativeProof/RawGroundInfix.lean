import audit.NativeProof.RawGroundSort

namespace NativeProof.RawGround

/-- Direct meaning of the Ukehi arithmetic and comparison tokens in
Makoto's Int carrier, independently of the comparison reifier's inversions. -/
def intSource : Infix → Int → Int → Option V
  | .add, x,y => some (.z (x+y)) | .sub,x,y => some (.z (x-y))
  | .mul,x,y => some (.z (x*y)) | .div,x,y => some (.z (x/y)) | .mod,x,y => some (.z (x%y))
  | .eq,x,y => some (.p (decide (x=y))) | .ne,x,y => some (.p (decide (x≠y)))
  | .lt,x,y => some (.p (decide (x<y))) | .le,x,y => some (.p (decide (x≤y)))
  | .gt,x,y => some (.p (decide (x>y))) | .ge,x,y => some (.p (decide (x≥y)))
  | _,_,_ => none

theorem integer_source (op : Infix) (x y : Int) :
    combine (evaluator sourceInstruction) op (.z x) (.z y)=intSource op x y := by
  cases op <;> simp [combine,evaluator,sourceInstruction,decode,carrier,kind,intSource,GroundValues.arith]
  all_goals first | congr 2; apply Bool.eq_iff_iff.mpr; simp | rfl

def propSource (op : Infix) (p q : Prop) [Decidable p] [Decidable q] : Option V :=
  match op with
  | .eq | .iff => some (.p (decide (p ↔ q)))
  | .ne => some (.p (decide (¬(p ↔ q))))
  | .and => some (.p (decide (p ∧ q))) | .or => some (.p (decide (p ∨ q)))
  | .imp => some (.p (decide (p → q))) | _ => none

theorem proposition_source (op : Infix) (p q : Prop) [Decidable p] [Decidable q] :
    (match early op (.p (decide p)) with
     | some v => some v
     | none => combine (evaluator sourceInstruction) op (.p (decide p)) (.p (decide q))) =
    propSource op p q := by
  cases op <;> by_cases hp : p <;> by_cases hq : q <;>
    simp [early,short,combine,evaluator,sourceInstruction,decode,carrier,kind,propSource,hp,hq]

/-- Boolean data and proofs have different carriers even when both happen
to be true. The pinned noncomputable toBool takes exactly a proposition. -/
theorem prelude_toBool (p : Prop) [Decidable p] :
    (evaluator sourceInstruction).primitive (builtin "Makoto.toBool") [.p (decide p)]=some (.b (Makoto.toBool p)) := by
  by_cases h : p <;> simp [builtin,evaluator,decode,sourceInstruction,Makoto.toBool,h]

end NativeProof.RawGround
