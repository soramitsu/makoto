import ScalarHostSeries
import CoreVCEntryRelease

/-! The header, raw inventories, file names and original Core digest
    are checked on the supplied package. The verifier supplies host
    observations instead of an arithmetic replay budget. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option maxRecDepth 8192

/-- A route supplies a verified generator and a deterministic plan
    for lowering the goals of this scalar language. -/
structure Route where
  generate : Schema.Program → Option (List Goal)
  suggest : Suggest
  correct : Schema.Program → Prop
  prove : ∀ p gs, generate p = some gs → Valid gs → correct p

structure Packet where
  base : Bytes
  goals : List Goal
  receipts : List Receipt

def inspect (route : Route) (prelude : Bytes) (x : Package) : Option Packet := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let labels ← Identity.labels doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let gs ← route.generate p
  let rs ← attach x.files h.rows
  guard (CoreBytes.encode 256 doc = some (Verify.packBytes x.ofuda))
  guard (CoreBytes.encode 256 tree = some (Verify.packBytes x.core))
  guard (Published.Aligned x.files h.rows gs)
  guard (Identity.Bound prelude x labels h gs)
  guard (Entry.namedMain doc)
  guard (formatted ⟨2,gs,gs.map Goal.lines⟩)
  return ⟨h.base,gs,rs⟩

def Released (route : Route) (calls : RuntimeRefinement.Calls) (prelude : Bytes) (x : Package) :=
  ∃ packet, inspect route prelude x = some packet ∧
    Each (Item route.suggest calls packet.base) packet.goals packet.receipts

variable {calls : RuntimeRefinement.Calls} {route : Route} {prelude : Bytes} {x : Package}

theorem sound (src : Source calls) (ok : Released route calls prelude x) :
    ∃ doc h labels p gs rs,
      Verify.parse 256 x.ofuda = some doc ∧ Entry.namedMain doc = true ∧
      Identity.labels doc = some labels ∧ clean doc h.rows.length = true ∧
      CoreBytes.Projected (Verify.packBytes x.ofuda) Published.decode h ∧
      CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p ∧
      route.generate p = some gs ∧ Published.Aligned x.files h.rows gs ∧
      Associated x.files h.rows rs ∧ Identity.Bound prelude x labels h gs ∧
      gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧
      Each (Certified src.kernel h.base) gs rs ∧ Valid gs ∧ route.correct p := by
  obtain ⟨packet,seen,traces⟩ := ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at seen
  obtain ⟨doc,read,h,pub,labels,tag,tree,_,p,decoded,gs,gen,rs,files,
    _,encoded,_,core,_,alignment,_,ids,_,named,_,fmt,rfl⟩ := seen
  have cert := certified src traces
  have valid := all_valid cert
  have order := Native.ledger (inv := ⟨2,gs,gs.map Goal.lines⟩) (by simpa [guard] using fmt) cert
  refine ⟨doc,h,labels,p,gs,rs,read,?_,tag,(decoded_clean pub).1,
    ⟨256,doc,?_,pub⟩,⟨256,tree,?_,decoded⟩,gen,?_,attached files,?_,
    order.1,order.2.1,order.2.2,cert,valid,route.prove _ _ gen valid⟩
  · simpa [guard] using named
  · simpa [guard] using encoded
  · simpa [guard] using core
  · simpa [guard] using alignment
  · simpa [guard,Identity.Bound] using ids

theorem total (src : Source calls) (ok : Released route calls prelude x) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → route.correct p := by
  obtain ⟨_,_,_,p,_,_,_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,good⟩ := sound src ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q seen
  cases seen.unique read
  exact good

theorem failed (bad : inspect route prelude x = none) : ¬ Released route calls prelude x := by
  rintro ⟨packet,read,_⟩
  rw [bad] at read
  contradiction

theorem repeated {packet : Packet} (src : Source calls)
    (seen : inspect route prelude x = some packet)
    (bad : ¬ (packet.receipts.map Receipt.bytes).Nodup) : ¬ Released route calls prelude x := by
  rintro ⟨other,read,traces⟩
  cases Option.some.inj (seen.symm.trans read)
  have cert := certified src traces
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at seen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,gs,_,rs,_,_,_,_,_,_,_,_,_,_,_,_,fmt,rfl⟩ := seen
  exact bad (Native.ledger (inv := ⟨2,gs,gs.map Goal.lines⟩) (by simpa [guard] using fmt) cert).2.1

run_cmd do
  checkNativeProofAxioms ``sound
  checkNativeProofAxioms ``total
  checkNativeProofAxioms ``repeated

end Makoto.S1.ScalarHost
