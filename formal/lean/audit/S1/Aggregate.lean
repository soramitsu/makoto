import AggregateLedger
import CombinedCore

/-! Decode before dispatch. Each successful branch gives full correctness
    and completion of every observed finite cut. The fixed aggregate
    branch additionally ties every raw procedure and its typed inputs to
    order-independent replay, including cuts taken inside a child. -/
namespace Makoto.S1.Aggregate
open Loans Loans.Nested Loans.Nested.Borrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Prefixes (p : Schema.Program) (g : Graph) :=
  let d := g.env id
  let program := Sequence.program d
  ∀ i, 5 ≤ i → ∀ f, p.fns[i]? = some f →
    ∃ q, d.lookup i = some q ∧ ∀ s, Input p f s → ∀ t a,
      Run program (program.lookup i).body (some s) t .cut a →
      a ∧ ∃ u b, Observation.Fills program (program.lookup i).body (some s) t a
        (some u) (.ret .unit) b ∧ b ∧ Sequence.Final d i q s u ∧
        (∀ n > i, ∀ order, Sequence.Allowed order → Sequence.simulate d order n i s = some u) ∧
        ∀ n order v, Sequence.Allowed order → Sequence.simulate d order n i s = some v → v = u

theorem prefixes {p : Schema.Program} {g : Graph} {tickets : EvidenceTable} {calls : Bool}
    (ok : Verified p g tickets calls) : Prefixes p g := by
  intro i ge f found
  obtain ⟨q,seen,_,all⟩ := ok.all i ge f found
  refine ⟨q,seen,?_⟩
  intro s init t a cut
  obtain ⟨term,u,final,_,safe,replay,unique⟩ := all s init
  obtain ⟨v,flow,b,fill⟩ := Observation.complete term cut
  obtain ⟨_,ran,done,earlier⟩ := fill.observations
  obtain ⟨good,answer⟩ := safe v flow b ran
  obtain ⟨rfl,rfl⟩ := answer.resolve_left done
  exact ⟨earlier good,u,b,fill,good,final,replay,unique⟩

#print axioms prefixes
end Makoto.S1.Aggregate

namespace Makoto.S1.CoreVC.Native.Extended
open NativeProof Windows Loans.Nested.Borrow
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def aggregates (p : Schema.Program) :=
  !p.types.isEmpty || (p.fns.drop 5).any fun f => f.locals.any fun localDecl =>
    match localDecl.ty with
    | .Struct _ | .Array .. | .Slice _ => true
    | _ => false

def dispatch (p : Schema.Program) (n : Nat) (k : OpenLoans.Model)
    (prelude : List UInt8) (pkg : Published.Package) :=
  if aggregates p then Aggregate.check p prelude pkg else Combined.General.check n k prelude pkg

def inspect (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8)
    (pkg : Published.Package) : Option Bool := do
  let tree ← Verify.parse 256 pkg.core
  let p ← Schema.decode tree
  return decide (CoreBytes.encode 256 tree = some (Verify.packBytes pkg.core)) &&
    dispatch p n k prelude pkg

def check (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package) :=
  (inspect n k prelude pkg).getD false

def Guarantees (p : Schema.Program) (n : Nat) (k : OpenLoans.Model)
    (prelude : List UInt8) (pkg : Published.Package) :=
  if aggregates p then
    ∃ g, Aggregate.Ledger p prelude pkg g ∧
      Aggregate.Main p g ∧ Aggregate.Procedures p g ∧ Aggregate.Realized p g ∧
      Combined.General.Safe (Sequence.program (g.env id)) ∧ Aggregate.Prefixes p g
  else Combined.General.AllDeclarations p n k prelude pkg

variable {n : Nat} {k : OpenLoans.Model} {prelude : List UInt8}
    {pkg : Published.Package} {p : Schema.Program}

theorem dispatched (ok : check n k prelude pkg = true) :
    ∃ p, OpenLoans.Decoded pkg p ∧ dispatch p n k prelude pkg = true := by
  have yes : inspect n k prelude pkg = some true := by
    unfold check at ok
    cases h : inspect n k prelude pkg <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨tree,_,prog,decoded,bytes,pass⟩ := yes
  exact ⟨prog,⟨256,tree,bytes,decoded⟩,pass⟩

theorem sound (ok : check n k prelude pkg = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      Guarantees p n k prelude pkg := by
  obtain ⟨p,read,pass⟩ := dispatched ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q other
  cases read.unique other
  unfold Guarantees
  unfold dispatch at pass
  split <;> rename_i mode
  · rw [if_pos mode] at pass
    obtain ⟨g,ledger⟩ := Aggregate.ledger pass
    refine ⟨g,ledger,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,proved⟩ := ledger
    have safe := proved.entire.2.1
    exact ⟨proved.initial,proved.all,proved.nonvacuous,
      ⟨safe,Observation.progress safe⟩,Aggregate.prefixes proved⟩
  · rw [if_neg mode] at pass
    exact (Combined.General.declarations pass).2 p read

theorem excludes (read : OpenLoans.Decoded pkg p)
    (bad : ¬ Guarantees p n k prelude pkg) : check n k prelude pkg ≠ true :=
  fun ok => bad ((sound ok).2 p read)

#print axioms dispatched
#print axioms sound
#print axioms excludes
end Makoto.S1.CoreVC.Native.Extended
