import HostMixedReceiptLookup

/-! When an actual sorted-sequence premise is present, instantiate
    its two indices in the comparison direction suggested by the claim.
    Keep all four endpoint conditions. The order interpretation comes
    from the checked declaration. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.OrderedReads

def selected : Term → Option (Term × Term × Bool)
  | .bin .lt (.get (.Int .U32) xs i) _ => some (xs,i,true)
  | .bin .gt (.get (.Int .U32) xs i) _ => some (xs,i,false)
  | _ => none

def indexFor (xs : Term) : Term → Option Term
  | .bin .eq _ (.get (.Int .U32) a j) => if a = xs then some j else none
  | _ => none

def orderedFact (xs i j : Term) : Term :=
  .bin .imp (Search.between (.int 0) i (.len xs))
    (.bin .imp (Search.between i j (.len xs)) (Search.le (Search.get xs i) (Search.get xs j)))

def sorted (g : Obligation) : Obligation :=
  match selected g.claim with
  | some (xs,i,up) =>
    let facts := (g.hyps.filterMap (indexFor xs)).eraseDups.map fun j =>
      if up then orderedFact xs i j else orderedFact xs j i
    if Search.ordered xs ∈ g.hyps then {g with hyps := g.hyps ++ facts} else g
  | none => g

def based (p : Schema.Program) (g : Obligation) : Obligation :=
  let h := Indexed.augment p (Fields.peel (Indexed.assumeIndex g))
  Contextual.norm (sorted h)

variable [m : Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}

theorem applied {xs i j : Term} (ordered : Search.Ordered (xs.val p ρ)) :
    (orderedFact xs i j).holds p ρ := by
  simp only [orderedFact,Term.holdsImp,Search.between,Term.holdsAnd,Search.le,Search.lt,
    Term.holdsLe,Term.holdsLt,Term.valLen,Term.valInt,Image.numInt,Search.get,Term.valGet]
  intro h k
  exact ordered _ h.1 h.2 _ k.1 k.2

theorem sortedAt (model : Search.Exact) (yes : (sorted g).Valid p) : g.Valid p := by
  unfold sorted at yes
  split at yes <;> try exact yes
  rename_i xs i up _
  dsimp only at yes
  split at yes <;> try exact yes
  rename_i present
  intro ρ typed facts
  have ordered := (Search.sortedHold model).mp (facts _ present)
  apply yes ρ typed
  intro h mem
  rcases List.mem_append.mp mem with old | new
  · exact facts _ old
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp new
  split <;> exact applied ordered

theorem prepared (recognized : Search.recognized p = true) (eqs : Raw.Full.Goal.Follows p m)
    (ok : (based p g).Valid p) : g.Valid p :=
  Indexed.arbitrary (Fields.restored (Indexed.augmented
    (sortedAt (Search.exactModel recognized eqs) (Contextual.normalized ok))))

end Receipts.OrderedReads

#print axioms Receipts.OrderedReads.applied
#print axioms Receipts.OrderedReads.sortedAt
#print axioms Receipts.OrderedReads.prepared
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
