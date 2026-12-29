import DataCallGuardFlowScan

/-! The static check supplies the entire call premise from the byte
    stream. Its direct checker uses the same typed questions as the
    existing single-comparison audit. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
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

def verify (p : Program) (depth : Nat) : Bool :=
  accepts Mixed.rule p && Scan.records p && (goals p depth).any (fun qs => qs.all fun pair => proves pair.2)

def checkedCore (bytes : List UInt8) (depth : Nat) : Option Program := do
  let p ← Subset.readCore bytes
  guard (verify p depth)
  return p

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

theorem valid (ok : verify p depth = true) : Discharged p depth := by
  obtain ⟨qs,found,rows⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨_,found,fun pair mem => sound (List.all_eq_true.mp rows pair mem)⟩

omit [Meaning] in
theorem verifiedBytes {bytes : List UInt8} {f : Func} {code : Block}
    {fid n : Nat} {args : List Value} {b : Budget}
    (passed : checkedCore bytes depth = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt (bytes.length+1) bytes fid args b n = .success out ∧
      Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt (bytes.length+1) bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  simp only [checkedCore,Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at passed
  obtain ⟨_,read,_,ok,rfl⟩ := passed
  obtain ⟨accepted,matched⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  exact fromBytes read accepted index body good (Scan.declared matched) (valid ok)


#print axioms checked
#print axioms fromBytes
#print axioms valid
#print axioms verifiedBytes
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
