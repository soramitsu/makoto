import WindowsPrefixRow
import WindowsPrefixTraversal

/-! The prefix and argument are both keys. Check both orders, all
    return obligations and the read bound on each complete row. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Domain (Plan prepare)
open Invocation (Request)

structure Evidence where
  bytes : Word
  rows : List Domain.Evidence
  deriving DecidableEq

def requestAt (q : Request) (xs : Word) := {q with input := oracle xs}

def issue (k : Plan) (q : Request) (width : Nat) (validate : Bool) (xs : Word) :
    Option Evidence := do
  let rows ← k.inputs.mapM (sample k (requestAt q xs) width validate)
  return ⟨xs,rows⟩

def build (k : Plan) (q : Request) (width cap : Nat) (validate : Bool) :
    Option (List Evidence) := do
  guard (room width cap)
  (words width).mapM (issue k q width validate)

def record (k : Plan) (q : Request) (width cap : Nat) := build k q width cap false

def verify (bs : List UInt8) (q : Request) (limit width cap : Nat)
    (es : List Evidence) : Option Plan := do
  let k ← prepare bs q.depth limit
  let fresh ← build k q width cap true
  guard (fresh = es)
  return k

variable {bs : List UInt8} {q : Request} {k : Plan} {limit width cap : Nat}
    {xs : Word} {e : Evidence} {es : List Evidence} {validate : Bool}

theorem issued : issue k q width validate xs = some e ↔
    e.bytes = xs ∧ k.inputs.mapM (sample k (requestAt q xs) width validate) = some e.rows := by
  simp only [issue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨ys,rows,rfl⟩
    exact ⟨rfl,rows⟩
  rintro ⟨rfl,rows⟩
  exact ⟨e.rows,rows,rfl⟩

theorem issuedIff (ok : prepare bs q.depth limit = some k) :
    issue k q width true xs = some e ↔ issue k q width false xs = some e ∧
      Domain.AllGoals bs (requestAt q xs) k := by
  have pass : (∀ x ∈ k.inputs, Domain.checkOne k (requestAt q xs) x = true) ↔
      Domain.AllGoals bs (requestAt q xs) k := by
    rw [← Domain.generatedAll (q := requestAt q xs) ok,Domain.checked,← List.all_eq_true,
      Domain.everyIff (q := requestAt q xs) ok]
    exact (and_iff_right ok).symm
  rw [issued,issued,← pass,and_assoc]
  exact and_congr_right fun _ => traversal (fun _ _ => sampleIff)

theorem built : build k q width cap validate = some es ↔
    257^width ≤ cap ∧ (words width).mapM (issue k q width validate) = some es := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,capacity]
  constructor
  · rintro ⟨_,fit,all⟩
    exact ⟨fit,all⟩
  rintro ⟨fit,all⟩
  exact ⟨(),fit,all⟩

theorem verified : verify bs q limit width cap es = some k ↔
    prepare bs q.depth limit = some k ∧ build k q width cap true = some es := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨k,ok,_,table,_,rfl,rfl⟩
    exact ⟨ok,table⟩
  rintro ⟨ok,table⟩
  exact ⟨k,ok,es,table,(),rfl,rfl⟩

theorem replayIff : verify bs q limit width cap es = some k ↔
    prepare bs q.depth limit = some k ∧ record k q width cap = some es ∧
      ∀ xs ∈ words width, Domain.AllGoals bs (requestAt q xs) k := by
  rw [verified,built,record,built]
  apply and_congr_right
  intro ok
  rw [and_assoc]
  exact and_congr_right fun _ => traversal (fun _ _ => issuedIff ok)

#print axioms issued
#print axioms issuedIff
#print axioms built
#print axioms verified
#print axioms replayIff
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
