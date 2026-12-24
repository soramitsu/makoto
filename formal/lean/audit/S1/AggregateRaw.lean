import AggregateReplay
import CoreVCNativeLedger

/-! Second replay using the actual positive conjunctions from the
    exported rule-2 syntax. Require the original binder order, goal
    digest and identifier. Only the search route is regenerated. -/
namespace Makoto.S1.Aggregate.Raw
open NativeProof CoreJson EvidenceReplay CoreVC.Native.Published Loans.Nested.Borrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def strings : List J → Option (List String)
  | [] => some []
  | .str s::ss => return s::(← strings ss)
  | _ => none

def read (a : Obligation) (doc : J) : Option Lengths.Source := do
  let .arr names ← field doc "binders" | none
  let .arr hyps ← field doc "hyps" | none
  return ⟨← strings names,hyps,← field doc "claim",a.root,a.via⟩

def original (base : Bytes) (a : Obligation) (r : Payload) (src : Lengths.Source) :=
  {ticket base a r with raw := src}

abbrev Aligned (a : Obligation) (r : Payload) (doc : J) (src : Lengths.Source) :=
  text doc "class" = some "bounds" ∧ text doc "id" = some a.label ∧
  digest doc "digest" = some r.1 ∧ src.binders = a.projection.binders

def check (base : Bytes) (a : Obligation) (r : Payload) (doc : J) :=
  match read a doc with
  | none => false
  | some src =>
    decide (Aligned a r doc src) &&
    (checkTicket a (original base a r src)).isSome

def Valid (base : Bytes) (a : Obligation) (r : Payload) (doc : J) :=
  ∃ src, read a doc = some src ∧ Aligned a r doc src ∧
    Lengths.Selected (original base a r src) a.label a.binder a.layout a.limit

theorem valid {base : Bytes} {a : Obligation} {r : Payload} {doc : J}
    (ok : check base a r doc = true) : Valid base a r doc := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i src parsed
  obtain ⟨same,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨⟩,yes⟩ := Option.isSome_iff_exists.mp pass
  exact ⟨_,parsed,of_decide_eq_true same,selected yes⟩

def series (base : Bytes) : List Obligation → List Payload → List J → Bool
  | [],[],[] => true
  | a::as,r::rs,x::xs => check base a r x && series base as rs xs
  | _,_,_ => false

theorem every {base : Bytes} {as : List Obligation} {rs : List Payload} {xs : List J}
    (ok : series base as rs xs = true) :
    as.length = rs.length ∧ rs.length = xs.length ∧
    ∀ (i : Nat) a, as[i]? = some a → ∃ r x, rs[i]? = some r ∧ xs[i]? = some x ∧
      Valid base a r x := by
  induction as generalizing rs xs with
  | nil => cases rs <;> cases xs <;> first | contradiction | exact ⟨rfl,rfl,by simp⟩
  | cons a as ih =>
    cases rs <;> cases xs <;> try contradiction
    rename_i r rs x xs
    obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨len,num,all⟩ := ih rest
    refine ⟨by simp [len],by simp [num],?_⟩
    intro i b eq
    cases i with
    | zero =>
      cases eq
      exact ⟨r,x,rfl,rfl,valid pass⟩
    | succ n => exact all n b eq

#print axioms valid
#print axioms every
end Makoto.S1.Aggregate.Raw
