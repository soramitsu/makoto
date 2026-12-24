import CounterAll
import CounterEvidence

/-! Separate the executable Core judgment from the evidence ledger.
    For each accepted package the two observations are about the same
    canonical Core. No production observation enters the Core proof. -/
namespace Makoto.S1.Counter
open NativeProof CoreJson Windows CoreVC.Native Published Identity SHA256
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def decode (fuel : Nat) (raw : Octets) : Option Shape := do
  let tree ← Verify.parse 256 raw
  let p ← Schema.decode tree
  guard (CoreBytes.encode 256 tree = some (Verify.packBytes raw))
  Read.check fuel p

def Projected (raw : Octets) := CoreBytes.Projected (Verify.packBytes raw) Schema.decode

theorem execution {fuel : Nat} {raw : Octets} {h : Shape} (ok : decode fuel raw = some h) :
    (∃ p, Projected raw p) ∧ ∀ p, Projected raw p → Checked p fuel h := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨tree,_,p,read,_,canon,pass⟩ := ok
  have yes : Projected raw p := ⟨256,tree,by simpa [guard] using canon,read⟩
  refine ⟨⟨p,yes⟩,?_⟩
  intro q seen
  cases CoreBytes.Projected.unique yes seen
  exact checked pass

namespace Packet

def identity (d : Labels) (g : Evidence.Input) :=
  (g.name,tagged "goal" (goalPayload d g.statement))

abbrev Authenticated (prelude : Octets) (pkg : Package) (d : Labels)
    (h : Index) (defs : String) (gs : List Evidence.Input) :=
  tagged "core" pkg.core = some h.core ∧
  tagged "definitions" (utf8 defs) = some d.definitions ∧
  tagged "prelude" prelude = some d.prelude ∧
  gs.map (identity d) = h.rows.map (fun r => (r.id,some r.goal)) ∧
  tagged "base" (basePayload d h.rows) = some h.base ∧
  pkg.files.all named = true ∧ gs ≠ [] ∧
  h.rows.map (fun r => (r.id,r.kind)) = gs.map (fun g => (g.name,g.kind)) ∧
  (h.rows.map Row.id).Nodup ∧ (h.rows.map Row.file).Nodup ∧
  (h.rows.map Row.file).Perm (pkg.files.map Prod.fst)

def inspect (prelude : Octets) (pkg : Package) (gs : List Evidence.Input) : Option Bool := do
  let doc ← Verify.parse 256 pkg.ofuda
  let h ← Aggregate.header doc
  let d ← labels doc
  let p ← Schema.decode (← Verify.parse 256 pkg.core)
  let names ← Aggregate.declarations p.types
  let rs ← attach pkg.files h.rows
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes pkg.ofuda)) &&
    Aggregate.proper doc h.rows.length && decide (Authenticated prelude pkg d h names.2 gs) &&
    Evidence.series h.base gs rs

def check (fuel : Nat) (prelude : Octets) (pkg : Package) (gs : List Evidence.Input) :=
  (decode fuel pkg.core).isSome && (inspect prelude pkg gs).getD false

def Ledger (prelude : Octets) (pkg : Package) (gs : List Evidence.Input) (p : Schema.Program) :=
  ∃ doc h d names rs, Verify.parse 256 pkg.ofuda = some doc ∧
    CoreBytes.encode 256 doc = some (Verify.packBytes pkg.ofuda) ∧
    Aggregate.header doc = some h ∧ Aggregate.proper doc h.rows.length = true ∧
    labels doc = some d ∧ Aggregate.declarations p.types = some names ∧
    Authenticated prelude pkg d h names.2 gs ∧ Associated pkg.files h.rows rs ∧
    Evidence.Every h.base gs rs

variable {prelude : Octets} {pkg : Package} {gs : List Evidence.Input} {fuel : Nat}

theorem sound (ok : check fuel prelude pkg gs = true) :
    ∃ p h, (∀ q, Projected pkg.core q ↔ q = p) ∧
      Checked p fuel h ∧ Ledger prelude pkg gs p := by
  obtain ⟨core,passed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨shape,got⟩ := Option.isSome_iff_exists.mp core
  have yes : inspect prelude pkg gs = some true := by
    cases h : inspect prelude pkg gs <;> simp [h] at passed ⊢
    exact passed
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨doc,read,h,header,d,labels,tree,raw,p,schema,names,defs,rs,files,
    ⟨⟨⟨canon,clean⟩,bound⟩,passed⟩⟩ := yes
  have projected : Projected pkg.core p := by
    simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
    obtain ⟨t,r,q,f,_,valid,_⟩ := got
    cases Option.some.inj (raw.symm.trans r)
    exact ⟨256,tree,by simpa [guard] using valid,schema⟩
  refine ⟨p,shape,fun q => ⟨fun seen => CoreBytes.Projected.unique seen projected,?_⟩,
    (execution got).2 p projected,doc,h,d,names,rs,read,canon,header,clean,labels,defs,bound,
    attached files,Evidence.every passed⟩
  rintro rfl
  exact projected

#print axioms sound
end Packet
#print axioms execution
end Makoto.S1.Counter
