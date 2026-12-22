import AggregateSemantics
import CoreVCNativeIdentity

/-! Read the raw Ofuda, ordered goal digests and complete evidence store.
    The declaration block is regenerated from Core. All tagged identities
    are checked, including every filename, before accepting a package. -/
namespace Makoto.S1.Aggregate
open NativeProof CoreJson EvidenceReplay CoreVC.Native Windows Loans.Nested.Borrow
open CoreVC.Native.Published CoreVC.Native.Identity SHA256
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def proper (j : J) (n : Nat) :=
  let key := "par" ++ "tial"
  names j == ["artifact","assumptions","base","capabilities","codegen","core","definitions",
    "edition","entry_points","environment","examples","interfaces","intrinsics","obligations",
    "ofuda","package","package_policy",key,"sources","stage","summary","toolchain"] &&
  natural j "ofuda" == some 1 && text j "edition" == some "2027" && text j "stage" == some "S0" &&
  empty j "assumptions" && empty j key && empty j "intrinsics" && profile j && balanced j n &&
  match field j "entry_points" with
  | some (.arr [.str name]) => name == "main::main"
  | _ => false

def header (j : J) : Option Index := do
  let items ← entries j
  let rows ← items.mapM decodeRow
  return ⟨← digest j "core",← digest j "base",rows⟩

def identity (d : Labels) (g : Obligation) :=
  (g.label,tagged "goal" (goalPayload d g.statement))

abbrev Bound (prelude : Octets) (pkg : Package) (d : Labels) (h : Index) (gen : Generated) :=
  tagged "core" pkg.core = some h.core ∧
  tagged "definitions" (utf8 gen.definitions) = some d.definitions ∧
  tagged "prelude" prelude = some d.prelude ∧
  gen.goals.map (identity d) = h.rows.map (fun r => (r.id,some r.goal)) ∧
  tagged "base" (basePayload d h.rows) = some h.base ∧
  pkg.files.all named = true

abbrev Aligned (pkg : Package) (h : Index) (gen : Generated) :=
  h.rows.map (fun r => (r.id,r.kind)) = gen.goals.map (fun g => (g.label,"bounds")) ∧
  (h.rows.map Row.file).Nodup ∧ (h.rows.map Row.file).Perm (pkg.files.map Prod.fst)

def payloads (rs : List Receipt) := rs.map (fun r => (r.digest,r.bytes))

def inspect (p : Schema.Program) (prelude : Octets) (pkg : Package) : Option Bool := do
  let doc ← Verify.parse 256 pkg.ofuda
  let h ← header doc
  let d ← labels doc
  let gen ← generate p
  let g ← Sequence.graph p
  let rs ← attach pkg.files h.rows
  return decide (CoreBytes.encode 256 doc = some (Verify.packBytes pkg.ofuda)) &&
    proper doc h.rows.length && decide (Bound prelude pkg d h gen ∧ Aligned pkg h gen) &&
    series h.base gen.goals (payloads rs) &&
    verify p g (oracle h.base gen.goals (payloads rs)) gen.calls

def check (p : Schema.Program) (prelude : Octets) (pkg : Package) :=
  (inspect p prelude pkg).getD false

def Ledger (p : Schema.Program) (prelude : Octets) (pkg : Package) (g : Graph) :=
  ∃ doc h d gen rs,
    Verify.parse 256 pkg.ofuda = some doc ∧
    CoreBytes.encode 256 doc = some (Verify.packBytes pkg.ofuda) ∧
    header doc = some h ∧ proper doc h.rows.length = true ∧ labels doc = some d ∧
    generate p = some gen ∧ Bound prelude pkg d h gen ∧ Aligned pkg h gen ∧
    Associated pkg.files h.rows rs ∧ Every h.base gen.goals (payloads rs) ∧
    Verified p g (oracle h.base gen.goals (payloads rs)) gen.calls

theorem ledger {p : Schema.Program} {prelude : Octets} {pkg : Package}
    (ok : check p prelude pkg = true) : ∃ g, Ledger p prelude pkg g := by
  have yes : inspect p prelude pkg = some true := by
    unfold check at ok
    cases h : inspect p prelude pkg <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨doc,read,h,index,d,lab,gen,orig,g,seen,rs,files,
    ⟨⟨⟨⟨canon,clean⟩,bound,aligned⟩,all⟩,pass⟩⟩ := yes
  exact ⟨g,doc,h,d,gen,rs,read,canon,index,clean,lab,orig,bound,aligned,
    attached files,every all,verified seen pass⟩

#print axioms ledger
end Makoto.S1.Aggregate
