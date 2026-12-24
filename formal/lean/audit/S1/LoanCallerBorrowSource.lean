import LoanCaller

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/- Check every serialized field of the four borrower declarations,
including their requires and ensures clauses, statement sites, local
origins, field projections and spans. The reference is the earlier
combined program, independent of both counter layouts and receipts.
Schema's comparator is private. Repeat its ordered comparison here. -/

mutual
  private def sameJSON : J → J → Bool
    | .nil, .nil => true
    | .bool x, .bool y => x == y
    | .nat x, .nat y => x == y
    | .str x, .str y => x == y
    | .arr xs, .arr ys => sameJSONItems xs ys
    | .obj xs, .obj ys => sameJSONFields xs ys
    | _, _ => false

  private def sameJSONItems : List J → List J → Bool
    | [], [] => true
    | x :: xs, y :: ys => sameJSON x y && sameJSONItems xs ys
    | _, _ => false

  private def sameJSONFields : List (String × J) → List (String × J) → Bool
    | [], [] => true
    | (k,x) :: xs, (l,y) :: ys => k == l && sameJSON x y && sameJSONFields xs ys
    | _, _ => false
end

mutual
  private theorem sameJSON_iff (x y : J) : sameJSON x y = true ↔ x = y := by
    cases x <;> cases y <;> simp [sameJSON, sameJSONItems_iff, sameJSONFields_iff]

  private theorem sameJSONItems_iff (xs ys : List J) : sameJSONItems xs ys = true ↔ xs = ys := by
    cases xs <;> cases ys <;> simp [sameJSONItems, sameJSON_iff, sameJSONItems_iff]

  private theorem sameJSONFields_iff (xs ys : List (String × J)) :
      sameJSONFields xs ys = true ↔ xs = ys := by
    cases xs <;> cases ys <;> simp [sameJSONFields]
    rename_i a _ b _
    cases a
    cases b
    simp [sameJSON_iff, sameJSONFields_iff]
end

def procedures (p : Schema.Program) : List J :=
  ((p.fns.drop 5).take 4).map Schema.Func.json

def Exact (p : Schema.Program) : Prop := procedures p = procedures merged

instance (p : Schema.Program) : Decidable (Exact p) :=
  decidable_of_iff (sameJSONItems (procedures p) (procedures merged) = true)
    (sameJSONItems_iff _ _)

theorem source (p : Schema.Program) (ok : Exact p) (i : Nat) :
    (procedures p)[i]? = (procedures merged)[i]? := congrArg (fun fs => fs[i]?) ok

#print axioms source
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
