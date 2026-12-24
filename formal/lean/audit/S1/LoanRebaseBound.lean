import LoanRebaseInputs

/-! Authenticate the complete ordered release. The receipt proof of the
loan propositions covers precisely its first sixteen positions. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000

private theorem pair {α β γ : Type} {xs : List α} {ys : List β} {f : α → γ} {g : β → γ}
    (same : xs.map f = ys.map g) {i : Nat} {x : α} {y : β}
    (left : xs[i]? = some x) (right : ys[i]? = some y) : f x = g y := by
  have both := congrArg (fun zs => zs[i]?) same
  simpa only [List.getElem?_map,left,right,Option.map_some,Option.some.injEq] using both

private theorem item {α : Type} (xs : List α) (i : Nat) (n : i < xs.length) :
    ∃ x, xs[i]? = some x := ⟨xs[i],List.getElem?_eq_getElem n⟩

def Authenticated (i : Nat) :=
  ∃ id statement key name raw c,
    manifest.rows[i]? = some (id,key,name) ∧ source[i]? = some (id,statement) ∧
    evidence[i]? = some raw ∧ certificates[i]? = some c ∧
    Identity.hash "goal" (Identity.goal manifest statement) = some key ∧
    Identity.hash "evidence" raw = some name ∧ EvidenceRead.read raw = some c ∧
    EvidenceWire.canonical c = some raw ∧ c.id = id ∧ Identity.spell c.goal = key ∧
    Identity.spell c.base = manifest.base

theorem position (i : Nat) (small : i < 24) : Authenticated i := by
  obtain ⟨⟨id,key,name⟩,r⟩ := item manifest.rows i small
  obtain ⟨⟨ident,statement⟩,s⟩ := item source i small
  obtain ⟨raw,b⟩ := item evidence i small
  obtain ⟨c,d⟩ := item certificates i small
  have g := pair recomputed s r
  have h := pair claimed d r
  change (ident,Identity.hash "goal" (Identity.goal manifest statement)) = (id,some key) at g
  change (c.id,some (Identity.spell c.goal)) = (id,some key) at h
  simp only [Prod.mk.injEq,Option.some.injEq] at g h
  have same := g.1
  subst ident
  refine ⟨id,statement,key,name,raw,c,r,s,b,d,g.2,pair named b r,pair decoded b d,
    pair encoded d b,h.1,h.2,?_⟩
  have all := congrArg (fun xs => xs[i]?) ordered
  simpa only [List.getElem?_map,d,Option.map_some,List.getElem?_replicate_of_lt small,
    Option.some.injEq] using all

theorem profiles : certificates.map (fun c =>
    EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared) =
    List.replicate 8 (some .original) ++ List.replicate 2 (some .field_slice) ++
      List.replicate 14 (some .original) := by decide +kernel

theorem certified {old file : Bytes} {e : Expected} {o : Observation}
    (ok : Rebased base old file e o) : Certified e file := by
  cases site : o.site with
  | ordinary leaf => exact regular (ok.ordinary site)
  | slice second => exact sliced (ok.slice site)

theorem stale {old file : Bytes} {e : Expected} {o : Observation}
    (ok : Rebased base old file e o) (different : base ≠ o.previous.base) :
    ¬ Certified e old := by
  rintro ⟨c,_,_,parsed,same,_⟩
  rw [ok.before] at parsed
  cases parsed
  exact different (congrArg Expected.base (ok.identity.symm.trans same.symm))

def LoanAt (i : Nat) :=
  ∃ old file c o,
    (Identity.ordered Index1.files)[i]? = some old ∧ evidence[i]? = some file ∧
    certificates[i]? = some c ∧ (Identity.ordered logs)[i]? = some o ∧
    Rebased base old file c.toExpected o ∧ c = o.current c.toExpected ∧
    EvidenceRead.read file = some { o.previous with base } ∧
    o.site.rebuild o.previous = some o.signedRows ∧
    (o.signedRows.zip c.weights).all (fun (m,w) => MixedReceipt.invoke kernel 2048 m w) = true ∧
    old ≠ file ∧ Certified c.toExpected file ∧ ¬ Certified c.toExpected old

theorem loanAt (i : Nat) (small : i < 16) : LoanAt i := by
  obtain ⟨old,file,c,o,a,b,d,t,ok,same,changed,different⟩ := align i small
  refine ⟨old,file,c,o,a,b,d,t,ok,same,ok.shared.2.1,ok.shared.1,?_,changed,certified ok,stale ok different⟩
  have equal := congrArg Cert.weights same
  change c.weights = o.previous.weights at equal
  rw [equal]
  exact ok.shared.2.2

def orderedPayload (m : Identity.Manifest) (goals : List (String × Option String)) :=
  Identity.base {m with rows := goals.map fun p => (p.1,p.2.getD "","")}

private theorem projectedBase (m : Identity.Manifest) :
    orderedPayload m (Identity.listed m) = Identity.base m := by
  simp only [orderedPayload,Identity.base,Identity.listed,List.map_map]
  rfl

theorem baseFromStatements :
    Identity.hash "base" (orderedPayload manifest (Identity.computed input manifest)) =
      some manifest.base := by
  rw [recomputed,projectedBase,hashBase]

theorem baseFromReceipts : Identity.hash "base"
    (orderedPayload manifest (certificates.map (fun c => (c.id,some (Identity.spell c.goal))))) =
      some manifest.base := by
  rw [claimed,projectedBase,hashBase]

theorem retained : source.take 16 = source1 := rfl

theorem unique {m : Identity.Manifest}
    (read : CoreBytes.Projected (Identity.pack dataOfuda) receive m) : m = manifest :=
  read.unique projected

structure Bound16 : Prop where
  previous : Bound 1 r1 packet1
  read : CoreBytes.Projected (Identity.pack dataOfuda) receive manifest
  ofuda : Identity.hash "ofuda" dataOfuda = some packet.label
  core : Identity.hash "core" dataCore = some manifest.core
  packedCoreBytes : Identity.pack dataCore = packedCore
  definitions : Identity.hash "definitions" definitionsData = some manifest.definitions
  prelude : Identity.hash "prelude" preludeData = some manifest.prelude
  goals : Identity.computed input manifest = Identity.listed manifest
  orderedBase : Identity.hash "base" (Identity.base manifest) = some manifest.base
  fromStatements : Identity.hash "base" (orderedPayload manifest (Identity.computed input manifest)) =
    some manifest.base
  fromReceipts : Identity.hash "base"
    (orderedPayload manifest (certificates.map (fun c => (c.id,some (Identity.spell c.goal))))) =
    some manifest.base
  statements : source.take 16 = source1
  digests : evidence.map (Identity.hash "evidence") = Identity.fileKeys manifest
  parsed : evidence.map EvidenceRead.read = certificates.map some
  canonical : certificates.map EvidenceWire.canonical = evidence.map some
  claimed : certificates.map (fun c => (c.id,some (Identity.spell c.goal))) = Identity.listed manifest
  bases : certificates.map (fun c => Identity.spell c.base) = List.replicate 24 manifest.base
  selected : certificates.map (fun c =>
      EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared) =
      List.replicate 8 (some .original) ++ List.replicate 2 (some .field_slice) ++
        List.replicate 14 (some .original)
  fresh : Identity.spell base = manifest.base ∧ manifest.base ≠ manifest1.base
  rows : ∀ i, i < 24 → Authenticated i
  loans : ∀ i, i < 16 → LoanAt i
  replays : Issued 1 identities files
  inventory : actualInventory = Index1.actualInventory
  accepted : actualInventory
  obligations : Claims.Obligations 1

theorem bound : Bound16 :=
  ⟨bound1,projected,hashOfuda,hashCore,packed,checkDefinitions,checkPrelude,recomputed,
   hashBase,baseFromStatements,baseFromReceipts,retained,named,decoded,encoded,claimed,ordered,
   profiles,rebased,position,loanAt,issued,sameInventory,original,closed⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
