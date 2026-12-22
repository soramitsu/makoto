import CombinedTable

/-! A package checker for procedures with both moves and loans. The article of
evidence for each claim is checked by the same arithmetic replay as
OpenCore. The procedure table and all goals come from the decoded Core. -/
namespace Makoto.S1.CoreVC.Native.Combined
open OpenLoans Bridge NativeProof EvidenceReplay Windows CoreJson Published
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000


/-- A combined termination obligation can require more branch steps
    than the small-table scheduler predicts even with one final row. -/
def extend (p : Verify.Plan) := {p with fuel := max p.fuel 1024}

def plans (gs : List Goal) (rs : List Receipt) : Option (List Verify.Plan) := do
  return (← Mixed.plans gs rs).map extend

def inspect (k : Model) (prelude : List UInt8) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let ds ← Linear.Combined.interpret p
  let gs ← Mutable.generate (ds.map Linear.erase)
  let rs ← attach x.files h.rows
  let ps ← Combined.plans gs rs
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (Verify.packBytes x.core) ∧ Published.Aligned x.files h.rows gs ∧
      Identity.Bound prelude x labels h gs) &&
    MixedEntry.mainOnly doc && (Mixed.inventory gs).wellFormed && formatted (Mixed.inventory gs) &&
    series k h.base gs rs ps

def check (k : Model) (prelude : List UInt8) (x : Package) := (inspect k prelude x).getD false

variable {k : Model} {prelude : List UInt8} {pkg : Package}

theorem ledger (ok : check k prelude pkg = true) :
    ∃ p t, Decoded pkg p ∧ Linear.Combined.interpret p = some t ∧
      OpenLoans.Ledger k prelude pkg (t.map Linear.erase) := by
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

#print axioms ledger
end Makoto.S1.CoreVC.Native.Combined
