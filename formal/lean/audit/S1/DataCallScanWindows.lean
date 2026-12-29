import DataCallScanBytes
import DataSubsetCert

/-! A successful empty scan and ordinary whole-program place checks
    suffice for the call rules at every admissible entry. The permitted
    outcomes still include arithmetic faults and budget limits. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

def automatic (p : Program) : Bool :=
  accepts places p && (scan p).any List.isEmpty

def review (bytes : List UInt8) : Option Program := do
  let p ← Subset.readCore bytes
  guard (automatic p)
  return p

theorem emptyScan {bytes : List UInt8} {p : Program} {f : Func} {code : Block}
    {fid n : Nat} {args : List Value} {b : Budget}
    (passed : review bytes = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt (bytes.length+1) bytes fid args b n = .success out ∧
      Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt (bytes.length+1) bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  simp only [review,Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    automatic,Bool.and_eq_true,Option.any_eq_true,List.isEmpty_iff,Option.pure_def,Option.some.injEq] at passed
  obtain ⟨_,read,_,⟨ok,_,ran,rfl⟩,rfl⟩ := passed
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  exact withSites read ok index body good ran (by simp)

#print axioms emptyScan
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
