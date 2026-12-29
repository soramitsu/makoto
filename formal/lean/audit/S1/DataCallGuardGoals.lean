import DataCallGuardScan

/-! A guarded static checker with one logical premise per generated row.
    Every call occurrence is considered, even with repeated numeric sites.
    No execution trace, annotation or separate path premise is needed. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open Scan (declarations issued)

def goals (p : Program) (depth : Nat) : Option (List (Nat × Obligation)) := do
  let sites ← scan p depth
  return sites.flatMap issued

def Discharged [Meaning] (p : Program) (depth : Nat) : Prop :=
  ∃ qs, goals p depth = some qs ∧ ∀ pair ∈ qs, pair.2.Valid p

variable [Meaning] {p : Program} {f : Func} {b : Budget} {depth : Nat}

theorem checked (decl : declarations p) (all : Discharged p depth) :
    ∃ sites, scan p depth = some sites ∧ All p sites ∧ ∀ a ∈ sites, Checked a p := by
  obtain ⟨qs,ran,valid⟩ := all
  simp only [goals,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ran
  obtain ⟨sites,scanOk,rfl⟩ := ran
  have rows := scanned decl scanOk
  refine ⟨sites,scanOk,rows.covers _ (fun _ h => h),fun a mem => rows.checked a mem ?_⟩
  intro q hit
  exact valid (a.caller,q) (List.mem_flatMap.mpr
    ⟨a,mem,List.mem_map.mpr ⟨q,hit,rfl⟩⟩)

theorem fromBytes {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (ok : accepts Mixed.rule p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (decl : declarations p) (all : Discharged p depth) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  obtain ⟨sites,_,covered,cert⟩ := checked decl all
  exact withSites read ok index body good covered cert

#print axioms checked
#print axioms fromBytes
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
