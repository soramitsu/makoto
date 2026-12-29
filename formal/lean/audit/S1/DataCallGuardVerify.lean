import DataCallGuardGoals
import DataCallScanVerify

/-! Close a disequality only when the generated hypotheses mention
    that exact pair of variables with the same types. Keep the
    fixed-array bound checker for ordinary calls in the same program. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def samePair (i j : Goal.Name) : Term → Bool
  | .bin .ne (.var l) (.var r) => decide (i = l ∧ j = r)
  | _ => false

def direct (q : Obligation) : Bool :=
  match q.claim with
  | .bin .ne (.var i) (.var j) => q.hyps.any (samePair i j)
  | _ => false

def proves (q : Obligation) : Bool := direct q || Scan.proves q

def verify (p : Program) (depth : Nat) : Bool :=
  accepts Mixed.rule p && Scan.records p && (goals p depth).any (fun qs => qs.all fun pair => proves pair.2)

def checkedCore (bytes : List UInt8) (depth : Nat) : Option Program := do
  let p ← Subset.readCore bytes
  guard (verify p depth)
  return p

variable {p : Program} {q : Obligation} {depth : Nat}

theorem sound [Meaning] (ok : proves q = true) : q.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with dup | fixed
  · intro ρ _ facts
    unfold direct at dup
    split at dup <;> try contradiction
    rename_i i j claimEq
    obtain ⟨h,mem,hit⟩ := List.any_eq_true.mp dup
    unfold samePair at hit
    split at hit <;> try contradiction
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    rw [claimEq]
    exact facts _ mem
  · exact Scan.sound fixed

theorem valid [Meaning] (ok : verify p depth = true) : Discharged p depth := by
  obtain ⟨qs,found,rows⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨_,found,fun pair mem => sound (List.all_eq_true.mp rows pair mem)⟩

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

#print axioms sound
#print axioms valid
#print axioms verifiedBytes
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
