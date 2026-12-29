import DataCallScanGoals
import DataCallOrigin

/-! For static call rows the listing, function identity and type facts
    follow from the decoded program, the caller stack and its store.
    The caller supplies no trace invariant. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

variable [Meaning] {p : Program} {f : Func} {b : Budget}

theorem byRule {r : Rule} {needs : Needs} {sites : List Site} {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (law : Lends r needs) (ok : accepts r p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (ran : scan p = some sites)
    (atSite : ∀ {M z t}, Inv r p M z t → Facts sites p z t → Owes needs p z t) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  refine ⟨uniqueAt read,Calls.fromBytesAt read law ok index body good ?_⟩
  intro c m begins
  refine along law ok (sites := sites) (fun inv facts => atSite inv facts) (entered (ofAccepts ok begins.2.1 begins.2.2.1) begins)
    (bootSynced begins.1 begins.2.2.1) ?_
  intro n z s path inv w k x next dst i xs ghosts h g top found kind here target need
  obtain ⟨body,code,mem⟩ := Origin.reached begins path top found here
  obtain ⟨_,⟨j,st,stands,_,model,_⟩,_⟩ := inv.both
  cases Option.some.inj (stands.fn.symm.trans here)
  exact known ran here code mem kind target need model

theorem withSites {sites : List Site} {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (ran : scan p = some sites) (cert : ∀ a ∈ sites, Checked a p) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) :=
  byRule read placesLend ok index body good ran (fun inv facts => owes cert inv facts)

theorem fromBytes {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (decl : declarations p) (all : All p) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  obtain ⟨_,ran,cert⟩ := checked decl all
  exact withSites read ok index body good ran cert

#print axioms byRule
#print axioms withSites
#print axioms fromBytes
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
