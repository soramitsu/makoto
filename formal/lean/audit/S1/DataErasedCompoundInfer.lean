import DataErasedCompoundProof

/-! Recover candidate actuals at a source call by pairing generated
    declaration conclusions with generated call laws in order. These
    proposals are untrusted. The independent checker still requires
    the exact claim, every premise and each expression's carrier. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- A structural proposal only. There is no search over variable ids. -/
def propose : Term → Term → List (Nat × Term)
  | .var (.free i _),t => [(i,t)]
  | .node _ _ a,.node _ _ u | .not a,.not u | .neg a,.neg u | .bnot a,.bnot u
  | .test _ a,.test _ u | .pow a,.pow u | .len a,.len u | .fill _ a,.fill _ u
  | .field _ _ a,.field _ _ u | .isSome a,.isSome u | .tag _ a,.tag _ u
  | .payload _ _ _ a,.payload _ _ _ u | .app _ a,.app _ u
  | .all _ _ a,.all _ _ u | .any _ _ a,.any _ _ u => propose a u
  | .cons a b,.cons u v | .bin _ a b,.bin _ u v | .word _ _ _ a b,.word _ _ _ u v
  | .get _ a b,.get _ u v | .update _ _ a b,.update _ _ u v => propose a u ++ propose b v
  | .ite a b c,.ite u v w | .set _ a b c,.set _ u v w | .part a b c,.part u v w
  | .loan a b c,.loan u v w | .pick _ _ _ a b c,.pick _ _ _ u v w =>
    propose a u ++ propose b v ++ propose c w
  | .splice a b c d,.splice u v w x => propose a u ++ propose b v ++ propose c w ++ propose d x
  | _,_ => []

def suggestions (p : Program) (rows : Rows) (i : Nat) (site : Option Nat) (j : Nat) :
    Option (List (Nat × Term)) := do
  let (idx,gs) ← rows[i]?
  guard (i = idx)
  let ds ← LemmaQuestions.goals p j
  let declared := ds.filter Transfer.conclusion
  let calls := gs.filter fun g => g.site == site && g.cls == .lemmaLaw
  guard (declared.length = calls.length)
  return (declared.zip calls).flatMap fun pair => propose pair.1.claim pair.2.claim

def infer (p : Program) (rows : Rows) : MapAt := fun i site j =>
  let found := (suggestions p rows i site j).getD []
  fun k => ((found.lookup k).bind actual).getD (.slot k)

def verifyAuto (bs : List UInt8) (level dep : Nat → Nat) (fuel n : Nat) :=
  verifyUsing infer bs level dep fuel n

theorem verifiedAuto {p : Program} {rows : Rows} {bs : List UInt8}
    {level dep : Nat → Nat} {n fuel : Nat}
    (ok : verifyAuto bs level dep fuel n = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := verifiedUsing ok

#print axioms verifiedAuto
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
