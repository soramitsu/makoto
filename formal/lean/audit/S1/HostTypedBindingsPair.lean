import HostTypedBindings

/-! Recheck both sets of addressed files. Compare source commitments
    across architectures while retaining each architecture's build,
    base and evidence bytes. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
open NativeProof EvidenceReplay EvidenceWire CoreJson CoreVC.Native
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs xf yf file : Bytes} {xs ys files : List Bytes} {x y h : Ledger}

structure Bound (bs file : Bytes) (files : List Bytes) (h : Ledger) : Prop where
  decode : Files.decode file = some h
  projection : ∀ other, Represents file other ↔ other = h
  original : Ofuda.decode file = some h.header
  core : SHA256.tagged "core" bs = some h.core
  base : SHA256.tagged "base" (baseBytes h) = some h.header.base
  present : h.header.entries ≠ []
  ids : (h.header.entries.map (·.id)).Nodup
  addresses : (h.header.entries.map (·.evidence)).Nodup
  evidence : files.map (SHA256.tagged "evidence") =
    h.header.entries.map (fun e => some e.evidence)
  certs : Ofuda.headers h.header files = true

theorem bound {key : Bytes} (tag : SHA256.tagged "core" bs = some key)
    (ok : inspect key file files = some h) : Bound bs file files h := by
  obtain ⟨read,same,base,present,ids,names,ev,stamps⟩ := inspected.mp ok
  obtain ⟨unique,_,old⟩ := unique read
  exact ⟨read,unique,old,same ▸ tag,base,present,ids,names,ev,stamps⟩

theorem Bound.size (h₁ : Bound bs file files h) : files.length = h.header.entries.length := by
  simpa only [List.length_map] using congrArg List.length h₁.evidence

theorem Bound.address {i : Nat} {r : Ofuda.Entry} {raw : Bytes}
    (h₁ : Bound bs file files h) (pos : h.header.entries[i]? = some r)
    (atFile : files[i]? = some raw) : SHA256.tagged "evidence" raw = some r.evidence := by
  simpa only [List.getElem?_map,pos,atFile,Option.map_some,Option.some.injEq] using
    congrArg (fun l => l[i]?) h₁.evidence

theorem Bound.atPosition {i : Nat} {r : Ofuda.Entry}
    (h₁ : Bound bs file files h) (pos : h.header.entries[i]? = some r) :
    ∃ raw c, files[i]? = some raw ∧ SHA256.tagged "evidence" raw = some r.evidence ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      c.toExpected = h.header.ask r := by
  obtain ⟨raw,c,loc,rest⟩ := Ofuda.certAt h₁.certs pos
  exact ⟨raw,c,loc,h₁.address pos loc,rest⟩

def check (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes) :
    Option (Ledger × Ledger) := do
  let key ← SHA256.tagged "core" bs
  let x ← inspect key xf xs
  let y ← inspect key yf ys
  guard (Ofuda.paired x.header y.header &&
    decide (x.definitions = y.definitions ∧ x.prelude = y.prelude))
  return (x,y)

theorem checked (ok : check bs xf xs yf ys = some (x,y)) :
    Bound bs xf xs x ∧ Bound bs yf ys y ∧
    Ofuda.paired x.header y.header = true ∧ x.core = y.core ∧
    x.definitions = y.definitions ∧ x.prelude = y.prelude := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,tag,_,left,_,right,_,⟨pair,labels⟩,rfl,rfl⟩ := ok
  have a := bound tag left
  have b := bound tag right
  exact ⟨a,b,pair,Option.some.inj (a.core.symm.trans b.core),labels⟩

#print axioms bound
#print axioms Bound.size
#print axioms Bound.address
#print axioms Bound.atPosition
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
