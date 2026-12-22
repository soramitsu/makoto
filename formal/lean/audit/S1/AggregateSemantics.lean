import AggregateInputs
import AggregateChains
import LoanForwardProgram

/-! Build the proof table and call effects from the package itself.
    The second traversal verifies the generated scripts against the
    independent procedure graph, including every recursive lookup. -/
namespace Makoto.S1.Aggregate
open NativeProof EvidenceReplay Loans Loans.Nested Loans.Nested.Borrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def oracle (base : Bytes) (gs : List Obligation) (rs : List Payload) : EvidenceTable :=
  let pairs := gs.zip rs
  fun i site =>
    (pairs.find? fun (g,_) => g.key == (i,site)).map fun (g,r) => (g,ticket base g r)

def scripts (p : Schema.Program) (g : Graph) (tickets : EvidenceTable) : Forward.Scripts :=
  (List.range g.entries.length).foldl
    (fun (previous : Forward.Scripts) i =>
      match (g.env id).lookup i,p.fns[i]? with
      | some q,some f =>
        let result := Forward.collect (g.env id) i q (files (tickets i)) previous (Lengths.scope f)
          (Lengths.inputs q) ((g.env id).code i)
        fun j => if j = i then result.getD [] else previous j
      | _,_ => previous)
    (fun _ => [])

def verify (p : Schema.Program) (g : Graph) (tickets : EvidenceTable) (calls : Bool) :=
  complete p g && inhabited p &&
    if calls then Forward.verify p g id (fun i => files (tickets i)) (scripts p g tickets)
    else Chains.verify p g tickets

def Realized (p : Schema.Program) (g : Graph) :=
  ∀ i, 5 ≤ i → ∀ f, p.fns[i]? = some f →
    ∃ q s, (g.env id).lookup i = some q ∧ Input p f s ∧ Sequence.Conclusion (g.env id) i q s

structure Verified (p : Schema.Program) (g : Graph) (tickets : EvidenceTable) (calls : Bool) :
    Prop where
  graph : Sequence.graph p = some g
  entire : Sequence.Entire (g.env id)
  all : Procedures p g
  nonvacuous : Realized p g
  initial : Main p g
  writes : calls = false → ∀ i q, (g.env id).lookup i = some q → ∀ s,
    Starts (g.env id).toWorld q s → ∃ es u,
      (g.env id).code i = .done (Lengths.instructions es) ∧
      scan g.types q.slots q.formals (Lengths.instructions es) s = some u ∧
      Sequence.Final (g.env id) i q s u ∧ Lengths.History i es s u
  effects : calls = true →
    Summary.Guarantee (Forward.post (g.env id) (scripts p g tickets)) (g.env id)

theorem verified {p : Schema.Program} {g : Graph} {tickets : EvidenceTable} {calls : Bool}
    (seen : Sequence.graph p = some g) (ok : verify p g tickets calls = true) :
    Verified p g tickets calls := by
  unfold verify at ok
  obtain ⟨both,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨covered,init⟩ := Bool.and_eq_true_iff.mp both
  have effects : calls = true →
      Summary.Guarantee (Forward.post (g.env id) (scripts p g tickets)) (g.env id) := by
    intro yes
    rw [if_pos yes] at pass
    exact Forward.sound pass
  have entire : Sequence.Entire (g.env id) := by
    split at pass <;> rename_i eq
    · have result := effects eq
      exact ⟨result.goals,result.correct,fun _ _ lookup _ => Sequence.conclude result.goals lookup⟩
    · exact Chains.total pass id
  have all := procedures seen covered entire
  refine ⟨seen,entire,all,?_,main covered all,?_,effects⟩
  · intro i ge f found
    obtain ⟨q,lookup,_,good⟩ := all i ge f found
    obtain ⟨s,start⟩ := witness init ge found
    exact ⟨q,s,lookup,start,good s start⟩
  · intro no i q found s initial
    rw [if_neg (by simp [no] : ¬ calls = true)] at pass
    exact Chains.run pass found initial

#print axioms verified
end Makoto.S1.Aggregate
