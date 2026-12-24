import OpenCoreUnbounded

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open NativeProof EvidenceReplay Windows CoreJson Published
abbrev Model := DirectAffineGoal.Kernel

namespace General
def ranks (p : Schema.Program) (n : Nat) : Calls.Rank :=
  let rows := p.fns.zipIdx.map fun (f,i) => Mixed.targets i n (f.body.getD [])
  let values := Auto.heights rows
  fun i => values[i]?.getD 0

def inspect (n : Nat) (k : Model) (prelude : List UInt8) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let gs ← regenerate p (ranks p n) n
  let rs ← attach x.files h.rows
  let ps ← Mixed.plans gs rs
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (Verify.packBytes x.core) ∧ Published.Aligned x.files h.rows gs ∧
      Identity.Bound prelude x labels h gs) &&
    MixedEntry.mainOnly doc && formatted (Mixed.inventory gs) && Verify.series k h.base gs rs ps
end General

inductive Mode where
  | general (n : Nat)
  | structured
  | mixed

def check (m : Mode) (k : Model) (prelude : List UInt8) (pkg : Package) :=
  match m with
  | .general n => (General.inspect n k prelude pkg).getD false
  | .structured => Structured.Replay.check k prelude pkg
  | .mixed => MixedEntry.check k prelude pkg

abbrev Decoded (pkg : Package) (p : Schema.Program) :=
  CoreBytes.Projected (Verify.packBytes pkg.core) Schema.decode p

def Source (p : Schema.Program) (gs : List Goal) : Mode → Prop
  | .general n => General.regenerate p (General.ranks p n) n = some gs
  | .structured => Structured.regenerate p = some gs
  | .mixed => ∃ i f, p.entry = some i ∧ p.fns[i]? = some f ∧ MixedEntry.goals p i f = some gs

def Ledger (m : Mode) (k : Model) (prelude : List UInt8) (x : Package) (p : Schema.Program) : Prop :=
  ∃ doc h d gs rs,
    Verify.parse 256 x.ofuda = some doc ∧ MixedEntry.mainOnly doc = true ∧
    CoreBytes.Projected (Verify.packBytes x.ofuda) Published.decode h ∧
    Identity.labels doc = some d ∧ clean doc h.rows.length = true ∧ Source p gs m ∧
    Identity.Bound prelude x d h gs ∧ Published.Aligned x.files h.rows gs ∧ Associated x.files h.rows rs ∧
    gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
    (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧
    Each (Certified k h.base) gs rs ∧ Valid gs

variable {m : Mode} {k : Model} {prelude : List UInt8} {x : Package} {p : Schema.Program}

theorem ledger (ok : check m k prelude x = true) :
    ∃ p, Decoded x p ∧ Ledger m k prelude x p ∧ Coverage p := by
  cases m with
  | general n =>
    have pass : General.inspect n k prelude x = some true := by
      unfold check at ok
      cases h : General.inspect n k prelude x <;> simp [h] at ok ⊢
      exact ok
    simp only [General.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨doc,read,h,decoded,d,labels,tree,_,p,actual,gs,regen,rs,files,ps,_,
      ⟨⟨⟨left,right,alignment,ids⟩,named⟩,fmt⟩,replay⟩ := pass
    have each := (Verify.complete_list replay).2
    have valid := all_valid each
    obtain ⟨count,unique,rows⟩ := Native.ledger fmt each
    exact ⟨p,⟨256,tree,right,actual⟩,
      ⟨doc,h,d,gs,rs,read,named,⟨256,doc,left,decoded⟩,labels,(decoded_clean decoded).1,
      regen,ids,alignment,attached files,count,unique,rows,each,valid⟩,General.sound regen valid⟩
  | structured =>
    obtain ⟨doc,h,d,p,gs,rs,read,main,proj,labels,cleaned,seen,regen,bound,aligned,
      assigned,size,unique,rows,certs,valid,_⟩ := Structured.Replay.sound ok
    exact ⟨p,seen,⟨doc,h,d,gs,rs,read,main,proj,labels,cleaned,regen,bound,aligned,assigned,size,
      unique,rows,certs,valid⟩,fromComplete (FullTrace.structured (Structured.sound regen valid))⟩
  | mixed =>
    obtain ⟨doc,h,d,p,i,f,gs,rs,read,main,proj,labels,cleaned,seen,entry,pos,regen,bound,
      aligned,assigned,size,unique,rows,certs,valid,good⟩ := MixedEntry.sound ok
    exact ⟨p,seen,⟨doc,h,d,gs,rs,read,main,proj,labels,cleaned,⟨_,_,entry,pos,regen⟩,bound,
      aligned,assigned,size,unique,rows,certs,valid⟩,fromComplete (FullTrace.entry good)⟩

#print axioms ledger
end Makoto.S1.CoreVC.Native.OpenCore
