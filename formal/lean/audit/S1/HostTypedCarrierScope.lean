import HostTypedCarrierPacket

/-! Bound variables are local to a quantifier or the selected match
    arm. Name lookup must not depend on any other ambient valuation.
    Quantifiers use the original Fit judgment, so check their actual
    types without changing them to a different carrier. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Scope
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def closeName (x : Nat) (xs : List Name) := xs.filter (· != .bound x)

def arm (x : Option Nat) (xs : List Name) : List Name :=
  match x with
  | none => xs
  | some i => closeName i xs

def names : Term → List Name
  | .var x => [x]
  | .int _ | .prop _ | .nil => []
  | .all i _ a | .any i _ a => closeName i (names a)
  | .pick _ _ x a b c => names a ++ arm x (names b) ++ names c
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .len a | .fill _ a
  | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a | .app _ a => names a
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b => names a ++ names b
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c => names a ++ names b ++ names c
  | .splice a b c d => names a ++ names b ++ names c ++ names d

def quantified : Term → List Schema.Ty
  | .var _ | .int _ | .prop _ | .nil => []
  | .all _ t a | .any _ t a => t :: quantified a
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .len a | .fill _ a
  | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a | .app _ a => quantified a
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b =>
    quantified a ++ quantified b
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c | .pick _ _ _ a b c =>
    quantified a ++ quantified b ++ quantified c
  | .splice a b c d => quantified a ++ quantified b ++ quantified c ++ quantified d

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi

def terms : Claim → List Term
  | .obligation g => g.claim :: g.hyps
  | .example t => [t]

def valid (p : Schema.Program) (n : Nat) (c : Claim) : Bool :=
  (terms c).all fun t =>
    (names t).all (fun x => (variables c).any (fun v => v.name == x)) &&
    (quantified t).all fun ty => (zero p n ty).isSome

variable {p : Schema.Program} {c : Claim} {t : Term} {ty : Schema.Ty} {n : Nat}

theorem available (ok : valid p n c = true) (use : t ∈ terms c) (occurs : ty ∈ quantified t) :
    ∃ d, Fit p false ty d := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have domain := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok t use)).2
  obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp domain ty occurs)
  exact ⟨d,zeroFit found⟩

#print axioms available
end Makoto.S1.Raw.Full.Goal.Carriers.Scope
