import audit.NativeProof.GroundValues

namespace NativeProof.GroundTerms
open GroundSource GroundValues

/-- Closed, typed computations from Ukehi's evaluator. A local binder
is instantiated with the value computed in its enclosing scope. -/
inductive Expr : Type → Type 1 where
  | literal (v : α) : Expr α
  | number (op : Arithmetic) (x y : Expr Int) : Expr Int
  | power (x : Expr Int) : Expr Int
  | word (op : BitOp) (w : Expr Nat) (s : Expr Bool) (x y : Expr Int) : Expr Int
  | less (x y : Expr Int) : Expr Bool
  | equals [DecidableEq α] (x y : Expr α) : Expr Bool
  | neg (p : Expr Bool) : Expr Bool
  | conjunction (p q : Expr Bool) : Expr Bool
  | disjunction (p q : Expr Bool) : Expr Bool
  | implies (p q : Expr Bool) : Expr Bool
  | branch (p : Expr Bool) (x y : Expr α) : Expr α
  | bind (x : Expr α) (body : α → Expr β) : Expr β
  | replicate (n : Expr Nat) (v : Expr Int) : Expr (List Int)
  | length (s : Expr (List Int)) : Expr Int
  | get (s : Expr (List Int)) (i : Expr Int) : Expr Int
  | set (s : Expr (List Int)) (i v : Expr Int) : Expr (List Int)
  | subrange (s : Expr (List Int)) (a b : Expr Int) : Expr (List Int)
  | push (s : Expr (List Int)) (v : Expr Int) : Expr (List Int)
  | concat (a b : Expr (List Int)) : Expr (List Int)

def meaning : Expr α → α
  | .literal v => v
  | .number op x y => arith op (meaning x) (meaning y)
  | .power x => Makoto.pow2 (meaning x)
  | .word op w s x y => GroundWord.prelude op (meaning w) (meaning s) (meaning x) (meaning y)
  | .less x y => decide (meaning x < meaning y)
  | @Expr.equals _ same x y => @decide _ (same (meaning x) (meaning y))
  | .neg p => !meaning p
  | .conjunction p q => meaning p && meaning q
  | .disjunction p q => meaning p || meaning q
  | .implies p q => !meaning p || meaning q
  | .branch p x y => if meaning p then meaning x else meaning y
  | .bind x body => meaning (body (meaning x))
  | .replicate n v => List.replicate (meaning n) (meaning v)
  | .length s => Makoto.Seq.len (meaning s)
  | .get s i => Makoto.Seq.get (meaning s) (meaning i)
  | .set s i v => Makoto.Seq.update (meaning s) (meaning i) (meaning v)
  | .subrange s a b => Makoto.Seq.subrange (meaning s) (meaning a) (meaning b)
  | .push s v => Makoto.Seq.push (meaning s) (meaning v)
  | .concat a b => Makoto.Seq.concat (meaning a) (meaning b)

def run (hostCap : Nat) : Expr α → Option α
  | .literal v => some v
  | .number op x y => do number op (←run hostCap x) (←run hostCap y)
  | .power x => do power (←run hostCap x)
  | .word op w s x y => do wordEval op (←run hostCap w) (←run hostCap s) (←run hostCap x) (←run hostCap y)
  | .less x y => do return GroundSource.compare .lt (←run hostCap x) (←run hostCap y)
  | @Expr.equals _ same x y => do return @decide _ (same (←run hostCap x) (←run hostCap y))
  | .neg p => do return !(←run hostCap p)
  | .conjunction p q => do if ←run hostCap p then run hostCap q else some false
  | .disjunction p q => do if ←run hostCap p then some true else run hostCap q
  | .implies p q => do if ←run hostCap p then run hostCap q else some true
  | .branch p a b => do if ←run hostCap p then run hostCap a else run hostCap b
  | .bind x body => do run hostCap (body (←run hostCap x))
  | .replicate n v => do return List.replicate (←run hostCap n) (←run hostCap v)
  | .length s => do return ((←run hostCap s).length : Int)
  | .get s i => do
    let list ← run hostCap s
    guard (list.length ≤ hostCap)
    return read hostCap list (←run hostCap i)
  | .set s i v => do
    let list ← run hostCap s
    guard (list.length ≤ hostCap)
    return update hostCap list (←run hostCap i) (←run hostCap v)
  | .subrange s a b => do return slice (←run hostCap s) (←run hostCap a) (←run hostCap b)
  | .push s v => do return (←run hostCap s) ++ [←run hostCap v]
  | .concat a b => do return (←run hostCap a) ++ (←run hostCap b)

/-- A failed primitive or unused branch needs no denotation claim. Every
successful closed computation has the meaning of its pinned source term. -/
theorem closed (cap : Nat) (x : Expr α) (v : α) (ok : run cap x=some v) : meaning x=v := by
  induction x with
  | literal a => exact Option.some.inj ok
  | number op a b ha hb =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,h⟩ := ok
    exact (by simpa [meaning,ha _ hx,hb _ hy] using arithmetic op x y v h)
  | power a ha =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    simpa [meaning,ha _ hx] using exponent x v h
  | word op w s a b hw hs ha hb =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨wi,hwi,sign,hsi,x,hx,y,hy,h⟩ := ok
    by_cases fitsWidth : wi≤wordLimit
    · rw [GroundWord.word _ _ _ _ _ fitsWidth] at h
      simpa [meaning,hw _ hwi,hs _ hsi,ha _ hx,hb _ hy] using Option.some.inj h
    · simp [wordEval,fitsWidth] at h
  | branch p a b hp ha hb =>
    obtain ⟨test,ht,h⟩ := Option.bind_eq_some_iff.mp ok
    cases test <;> simp_all [meaning]
  | conjunction p q hp hq | disjunction p q hp hq | implies p q hp hq =>
    obtain ⟨test,ht,h⟩ := Option.bind_eq_some_iff.mp ok
    cases test <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    all_goals first | (have right := hq _ h; simp [meaning,hp _ ht,right]) | (cases h; simp [meaning,hp _ ht])
  | bind a body ha hb =>
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp ok
    simpa [meaning,ha _ hy] using hb y _ h
  | get s i hs hi =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨list,hl,_,fits,value,hv,h⟩ := ok
    have bound : list.length≤cap := by simpa [guard] using fits
    rw [meaning,hs _ hl,hi _ hv,←read_correct _ _ _ bound]
    exact Option.some.inj h
  | set s i val hs hi hh =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨list,hl,_,fits,idx,hh₁,value,hh₂,h⟩ := ok
    have bound : list.length≤cap := by simpa [guard] using fits
    rw [meaning,hs _ hl,hi _ hh₁,hh _ hh₂,←update_correct _ _ _ _ bound]
    exact Option.some.inj h
  | subrange s a b hs ha hb =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ls,hl,i,hi,j,hj,h⟩ := ok
    rw [meaning,hs _ hl,ha _ hi,hb _ hj,←slice_correct]
    exact Option.some.inj h
  | length s hs | neg s hs =>
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp ok
    simpa [meaning,hs _ hy,Makoto.Seq.len] using Option.some.inj h
  | less a b ha hb | equals a b ha hb | replicate a b ha hb | push a b ha hb | concat a b ha hb =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,h⟩ := ok
    simpa [meaning,ha _ hx,hb _ hy,Makoto.Seq.concat,Makoto.Seq.push,GroundSource.compare] using Option.some.inj h

/-! The claim of a BigInt or BigUint example is rewritten before the evaluator
above runs on it. The rewrite can stop below a connective. -/

inductive BigSort where | int | prop
abbrev BigSort.carrier : BigSort → Type | .int => Int | .prop => Prop

/-- Forms of a closed claim. `connect` covers every operator whose folded
operands are not two integers, and `other` every form refused by the fold. -/
inductive Big : BigSort → Type where
  | int (n : Int) : Big .int
  | prop (b : Bool) : Big .prop
  | neg (a : Big .int) : Big .int
  | not (p : Big .prop) : Big .prop
  | number (op : BigNumber) (a b : Big .int) : Big .int
  | relation (op : BigRelation) (a b : Big .int) : Big .prop
  | connect (f : r.carrier → s.carrier → t.carrier) (a : Big r) (b : Big s) : Big t
  | branch (p : Big .prop) (a b : Big s) : Big s
  | other (v : s.carrier) : Big s

open Classical in
noncomputable def Big.meaning : Big s → s.carrier
  | .int n => n
  | .prop b => b=true
  | .neg a => -a.meaning
  | .not p => ¬p.meaning
  | .number op a b => bigArith op a.meaning b.meaning
  | .relation op a b => bigComparison op a.meaning b.meaning
  | .connect f a b => f a.meaning b.meaning
  | .branch p a b => if p.meaning then a.meaning else b.meaning
  | .other v => v

def Big.literal (n : Int) : Option (Big .int) :=
  if n.natAbs.log2<bigBits then some (.int n) else none

/-- Ukehi also limits the depth and number of visited terms. Those limits can
only turn a result into `none`. -/
def Big.fold : Big s → Option (Big s)
  | .int n => literal n
  | .prop b => some (.prop b)
  | .neg a => do
    let .int n ← a.fold | none
    literal (-n)
  | .not p => do return .not (←p.fold)
  | .number op a b => do
    match ←a.fold,←b.fold with
    | .int x,.int y => (bigNumber op x y).bind literal
    | a,b => some (.number op a b)
  | .relation op a b => do
    match ←a.fold,←b.fold with
    | .int x,.int y => some (.prop (bigRelation op x y))
    | a,b => some (.relation op a b)
  | .connect f a b => do return .connect f (←a.fold) (←b.fold)
  | .branch p a b => do
    let .prop test ← p.fold | none
    if test then a.fold else b.fold
  | .other _ => none

private theorem literal_meaning {n : Int} {t : Big .int} (ok : Big.literal n=some t) : t.meaning=n := by
  unfold Big.literal at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem big_fold (t u : Big s) (ok : t.fold=some u) : u.meaning=t.meaning := by
  induction t with
  | int n => exact literal_meaning ok
  | prop b => cases ok; rfl
  | neg a ha =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    cases x <;> try contradiction
    rw [literal_meaning h,Big.meaning,←ha _ hx]
    rfl
  | not p hp =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    cases h
    simp only [Big.meaning,hp _ hx]
  | number op a b ha hb =>
    simp only [Big.fold,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,h⟩ := ok
    have left := ha _ hx
    have right := hb _ hy
    split at h
    · obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      rw [literal_meaning h,Big.meaning,←left,←right]
      exact (big_arithmetic _ _ _ _ hv).symm
    · cases h
      simp only [Big.meaning,left,right]
  | relation op a b ha hb =>
    simp only [Big.fold,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,h⟩ := ok
    have left := ha _ hx
    have right := hb _ hy
    split at h
    · cases h
      rw [Big.meaning,Big.meaning,←left,←right]
      exact propext (big_comparison _ _ _)
    · cases h
      simp only [Big.meaning,left,right]
  | connect f a b ha hb =>
    simp only [Big.fold,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,h⟩ := ok
    cases h
    simp only [Big.meaning,ha _ hx,hb _ hy]
  | branch p a b hp ha hb =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    have test := hp _ hx
    cases x <;> try contradiction
    rename_i b
    simp only [Big.meaning] at test
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · rw [Big.meaning,if_neg (by rw [←test]; simp)]
      exact hb _ h
    · rw [Big.meaning,if_pos (by rw [←test])]
      exact ha _ h
  | other v => contradiction

/-- The goal receives the folded claim, or keeps its original claim. -/
theorem big_claim (t : Big .prop) : ((t.fold).getD t).meaning ↔ t.meaning := by
  cases h : t.fold with
  | none => exact Iff.rfl
  | some u => exact iff_of_eq (big_fold t u h)

end NativeProof.GroundTerms
