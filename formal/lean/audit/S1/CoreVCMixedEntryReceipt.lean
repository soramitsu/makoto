import CoreVCMixedEntry

/-! Replay the precise release, with the verified mixed generator applied
to the numeric procedure table. Identity, program execution and all call
events concern the unmodified released Core. -/
namespace Makoto.S1.CoreVC.Native.MixedEntry
open Bridge NativeProof EvidenceReplay Windows CoreJson Published
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def mainOnly (doc : J) : Bool :=
  match field doc "entry_points" with
  | some (.arr [.str name]) => name == "main::main"
  | _ => false

def goals (p : Schema.Program) (i : Nat) (f : Schema.Func) : Option (List Goal) :=
  let ds := Entry.table p i f
  Calls.Mixed.regenerate ds (Mixed.ranks ds) 32

def inspect (k : DirectAffineGoal.Kernel) (prelude : List UInt8) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let i ← p.entry
  let f ← p.fns[i]?
  let cs ← Entry.program f
  Entry.scan p f cs []
  let gs ← goals p i f
  let rs ← attach x.files h.rows
  let ps ← Mixed.plans gs rs
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (Verify.packBytes x.core) ∧ Published.Aligned x.files h.rows gs ∧
      Identity.Bound prelude x labels h gs) &&
    mainOnly doc && Entry.shape p i f && formatted (Mixed.inventory gs) && Verify.series k h.base gs rs ps

def check (k : DirectAffineGoal.Kernel) (prelude : List UInt8) (x : Package) :=
  (inspect k prelude x).getD false

variable {k : DirectAffineGoal.Kernel} {prelude : List UInt8} {x : Package}

theorem sound (ok : check k prelude x = true) :
    ∃ doc h d p i f gs rs,
      Verify.parse 256 x.ofuda = some doc ∧ mainOnly doc = true ∧
      CoreBytes.Projected (Verify.packBytes x.ofuda) Published.decode h ∧
      Identity.labels doc = some d ∧ clean doc h.rows.length = true ∧
      CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p ∧
      p.entry = some i ∧ p.fns[i]? = some f ∧ goals p i f = some gs ∧
      Identity.Bound prelude x d h gs ∧ Published.Aligned x.files h.rows gs ∧ Associated x.files h.rows rs ∧
      gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧
      Each (Certified k h.base) gs rs ∧ Valid gs ∧ Correct p := by
  have pass : inspect k prelude x = some true := by
    unfold check at ok
    cases h : inspect k prelude x <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨doc,read,h,decoded,d,labels,tree,_,p,actual,i,entry,f,pos,cs,seen,_,safe,
    gs,regen,rs,files,ps,_,⟨⟨⟨⟨left,right,alignment,ids⟩,named⟩,shape⟩,fmt⟩,replay⟩ := pass
  have each := (Verify.complete_list replay).2
  have valid := all_valid each
  obtain ⟨count,unique,rows⟩ := ledger fmt each
  have good := Calls.Mixed.sound
    ((Calls.Mixed.accepted_iff (ds := Entry.table p i f) (r := Mixed.ranks (Entry.table p i f))
      (n := 32) (inv := Mixed.inventory gs)).mpr ⟨regen,fmt⟩) valid
  exact ⟨doc,h,d,p,i,f,gs,rs,read,named,⟨256,doc,left,decoded⟩,labels,(decoded_clean decoded).1,
    ⟨256,tree,right,actual⟩,entry,pos,regen,ids,alignment,attached files,count,unique,rows,each,valid,
    main entry pos shape seen safe good⟩

theorem total (ok : check k prelude x = true) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → Correct p := by
  obtain ⟨_,_,_,p,_,_,_,_,_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,_,_,result⟩ := sound ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q seen
  cases read.unique seen
  exact result

#print axioms sound
#print axioms total
end Makoto.S1.CoreVC.Native.MixedEntry
