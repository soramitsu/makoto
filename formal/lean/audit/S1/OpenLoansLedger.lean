import OpenCore
import OpenLoansDecode
import OpenLoansEvidence
import MutRelease

/-! A package checker for whole-root word procedures. The article of
evidence for each claim is checked by the same arithmetic replay as
OpenCore. The procedure table and all goals come from the decoded Core. -/
namespace Makoto.S1.CoreVC.Native.OpenLoans
open Bridge NativeProof EvidenceReplay Windows CoreJson Published
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

abbrev Model := OpenCore.Model
abbrev Decoded := OpenCore.Decoded

def inspect (k : Model) (prelude : List UInt8) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let ds ← Mutable.OpenLoans.decode p
  let gs ← Mutable.generate ds
  let rs ← attach x.files h.rows
  let ps ← Mixed.plans gs rs
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (Verify.packBytes x.core) ∧ Published.Aligned x.files h.rows gs ∧
      Identity.Bound prelude x labels h gs) &&
    MixedEntry.mainOnly doc && (Mixed.inventory gs).wellFormed && formatted (Mixed.inventory gs) &&
    series k h.base gs rs ps

def check (k : Model) (prelude : List UInt8) (x : Package) := (inspect k prelude x).getD false

def Ledger (k : Model) (prelude : List UInt8) (x : Package) (ds : Mutable.Table) : Prop :=
  ∃ doc h d gs rs,
    Verify.parse 256 x.ofuda = some doc ∧ MixedEntry.mainOnly doc = true ∧
    CoreBytes.Projected (Verify.packBytes x.ofuda) Published.decode h ∧
    Identity.labels doc = some d ∧ clean doc h.rows.length = true ∧ Mutable.Matches ds (Mixed.inventory gs) ∧
    Identity.Bound prelude x d h gs ∧ Published.Aligned x.files h.rows gs ∧ Associated x.files h.rows rs ∧
    gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
    (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧
    Each (Certified k h.base) gs rs ∧ Valid gs

variable {k : Model} {prelude : List UInt8} {pkg : Package} {ds : Mutable.Table}

theorem ledger (ok : check k prelude pkg = true) :
    ∃ p t, Decoded pkg p ∧ Mutable.OpenLoans.decode p = some t ∧ Ledger k prelude pkg t := by
  have pass : inspect k prelude pkg = some true := by
    unfold check at ok
    cases h : inspect k prelude pkg <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨doc,read,h,decoded,d,labels,tree,_,p,actual,t,seen,gs,regen,rs,files,ps,_,
    ⟨⟨⟨⟨left,right,alignment,ids⟩,named⟩,wf⟩,fmt⟩,replay⟩ := pass
  have each := replayed replay
  have valid := all_valid each
  obtain ⟨count,unique,rows⟩ := Native.ledger fmt each
  exact ⟨p,t,⟨256,tree,right,actual⟩,seen,doc,h,d,gs,rs,read,named,⟨256,doc,left,decoded⟩,
    labels,(decoded_clean decoded).1,⟨regen,wf⟩,ids,alignment,attached files,count,unique,rows,each,valid⟩

theorem validity (record : Ledger k prelude pkg ds) :
    ∃ inv, Mutable.Matches ds inv ∧ Valid inv.goals := by
  obtain ⟨_,_,_,gs,_,_,_,_,_,_,generate,_,_,_,_,_,_,_,valid⟩ := record
  exact ⟨Mixed.inventory gs,generate,valid⟩

#print axioms ledger
#print axioms validity
end Makoto.S1.CoreVC.Native.OpenLoans
