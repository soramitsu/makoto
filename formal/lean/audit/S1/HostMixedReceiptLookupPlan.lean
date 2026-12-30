import HostMixedReceiptLookupRows

/-! Use syntax only to propose the literal list, search key and
    expected option. Require the generated request premises and
    original conclusion before any arithmetic replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lookup

open Search

def items : Term → Option (List Int)
  | .nil => some []
  | .cons (.int n) t => (n :: ·) <$> items t
  | _ => none

def data : Term → Option (List Int)
  | .bin .eq _ (.node _ .list t) => items t
  | _ => none

def requested : Term → Option Int
  | .pick _ _ _ _ (.bin .and _ (.bin .eq _ (.int k))) _ => some k
  | _ => none

def expected : Term → Option (Option Nat)
  | .bin .eq _ (.node _ .none .nil) => some none
  | .bin .eq _ (.node _ .some (.cons (.int n) .nil)) => some (some n.toNat)
  | _ => none

def select (g : Obligation) (xs : List Int) (k : Int) (w : Option Nat) : Option Obligation :=
  if decide (xs.length ≤ 16) &&
    g.binders.any (fun v => decide (v.id = 1 ∧ v.ty = opt)) &&
    (Search.request xs k).all (fun h => decide (h ∈ g.hyps)) &&
    decide (g.claim = Search.eq (o 3) (Search.reply w)) then
    some (plan g xs k w)
  else none

def project (g : Obligation) : Option Obligation := do
  let w ← expected g.claim
  let xs ← g.hyps.findSome? data
  let k ← g.hyps.findSome? requested
  select g xs k w

theorem accepted [Meaning] {p : Schema.Program} {g h : Obligation}
    (made : project g = some h) (ok : h.Valid p) : g.Valid p := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
  obtain ⟨_,_,_,_,_,_,seen⟩ := made
  unfold select at seen
  split at seen <;> try contradiction
  rename_i pass
  cases Option.some.inj seen
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true] at pass
  obtain ⟨⟨⟨_,carrier⟩,rows⟩,claim⟩ := pass
  exact projected carrier rows claim ok

end Receipts.Lookup

#print axioms Receipts.Lookup.accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
