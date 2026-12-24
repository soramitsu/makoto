import CoreVCStructuredCalls

/-! The ordered inventory includes every emitted main obligation.
Full production identities and arithmetic receipts are checked before
using the entry and procedure progress theorems. -/
namespace Makoto.S1.CoreVC.Native.Structured.Replay
open Bridge NativeProof EvidenceReplay Windows CoreJson Published
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def inspect (k : DirectAffineGoal.Kernel) (prelude : List UInt8) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let gs ← regenerate p
  let rs ← attach x.files h.rows
  let ps ← Mixed.plans gs rs
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (Verify.packBytes x.core) ∧ Published.Aligned x.files h.rows gs ∧
      Identity.Bound prelude x labels h gs) &&
    MixedEntry.mainOnly doc && formatted (Mixed.inventory gs) && Verify.series k h.base gs rs ps

def check (k : DirectAffineGoal.Kernel) (prelude : List UInt8) (x : Package) :=
  (inspect k prelude x).getD false

variable {k : DirectAffineGoal.Kernel} {prelude : List UInt8} {x : Package}

theorem sound (ok : check k prelude x = true) :
    ∃ doc h d p gs rs,
      Verify.parse 256 x.ofuda = some doc ∧ MixedEntry.mainOnly doc = true ∧
      CoreBytes.Projected (Verify.packBytes x.ofuda) Published.decode h ∧
      Identity.labels doc = some d ∧ clean doc h.rows.length = true ∧
      CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p ∧
      regenerate p = some gs ∧
      Identity.Bound prelude x d h gs ∧ Published.Aligned x.files h.rows gs ∧ Associated x.files h.rows rs ∧
      gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧
      Each (Certified k h.base) gs rs ∧ Valid gs ∧ Complete p (Mixed.ranks p) ∧ Verified p := by
  have pass : inspect k prelude x = some true := by
    unfold check at ok
    cases h : inspect k prelude x <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨doc,read,h,decoded,d,labels,tree,_,p,actual,
    gs,regen,rs,files,ps,_,⟨⟨⟨left,right,alignment,ids⟩,named⟩,fmt⟩,replay⟩ := pass
  have each := (Verify.complete_list replay).2
  have valid := all_valid each
  obtain ⟨count,unique,rows⟩ := ledger fmt each
  exact ⟨doc,h,d,p,gs,rs,read,named,⟨256,doc,left,decoded⟩,labels,(decoded_clean decoded).1,
    ⟨256,tree,right,actual⟩,regen,ids,alignment,attached files,count,unique,rows,each,valid,
    (complete regen valid).2.1,history (Structured.sound regen valid)⟩

theorem total (ok : check k prelude x = true) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p →
      Complete p (Mixed.ranks p) ∧ Verified p := by
  obtain ⟨_,_,_,p,_,_,_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,result⟩ := sound ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q seen
  cases read.unique seen
  exact result

#print axioms sound
#print axioms total
end Makoto.S1.CoreVC.Native.Structured.Replay
