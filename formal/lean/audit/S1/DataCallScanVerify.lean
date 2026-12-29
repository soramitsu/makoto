import DataCallScanRecords
import DataSubsetCert

/-! A small decision procedure for constant indices on fixed arrays.
    A length equality in the regenerated hypotheses must refer to
    exactly the same variable. No arithmetic hypothesis is guessed. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

def supportsBound (v : Goal.Name) (i : Int) : Term → Bool
  | .bin .eq (.len (.var w)) (.int n) => decide (v = w ∧ 0 ≤ i ∧ i < n)
  | _ => false

def proves (q : Obligation) : Bool :=
  match q.claim with
  | .bin .lt (.int i) (.len (.var v)) => q.hyps.any (supportsBound v i)
  | _ => false

variable {p : Program} {q : Obligation}

theorem sound [Meaning] (ok : proves q = true) : q.Valid p := by
  intro ρ _ facts
  unfold proves at ok
  split at ok <;> try contradiction
  rename_i i v right
  obtain ⟨h,mem,hit⟩ := List.any_eq_true.mp ok
  have known := facts h mem
  unfold supportsBound at hit
  split at hit <;> try contradiction
  obtain ⟨rfl,_,lt⟩ := of_decide_eq_true hit
  rw [Term.holdsEq] at known
  rw [right,Term.holdsLt,known]
  exact lt

def verify (p : Program) : Bool :=
  accepts places p && records p && (goals p).any (fun qs => qs.all fun pair => proves pair.2)

def checkedCore (bytes : List UInt8) : Option Program := do
  let p ← Subset.readCore bytes
  guard (verify p)
  return p

theorem valid [Meaning] (ok : verify p = true) : All p := by
  obtain ⟨qs,found,rows⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨_,found,fun pair mem => sound (List.all_eq_true.mp rows pair mem)⟩

theorem verifiedBytes {bytes : List UInt8} {f : Func} {code : Block}
    {fid n : Nat} {args : List Value} {b : Budget}
    (passed : checkedCore bytes = some p) (index : p.fns[fid]? = some f)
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
  exact fromBytes read accepted index body good (declared matched) (valid ok)

#print axioms sound
#print axioms valid
#print axioms verifiedBytes
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
