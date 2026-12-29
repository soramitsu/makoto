import HostMixedReceiptUniversal

/-! Instantiate integer universals only at eligible indices occurring
    in the claim. An instantiation retains the complete consequent
    and all guards in their original scope. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def indices : Term → List Term
  | .get _ _ i => [i]
  | .bin _ x y => indices x ++ indices y
  | .not t | .neg t | .test _ t => indices t
  | _ => []

def specialize (x : Term) : Term → Option Term
  | .all i ty b => if ty = .MathInt then bind i x b else none
  | _ => none

def valueIndex : Term → Bool
  | .var _ | .int _ | .neg _ | .len _ | .bin .sub _ _ | .bin .add _ _ => true
  | _ => false

def candidates (g : Obligation) : List Term :=
  match indices g.claim with
  | [] =>
    match g.claim with
    | .bin .le (.var x) _ => [Term.var x]
    | _ => []
  | xs => xs.eraseDups.take 8

def augment (p : Schema.Program) (g : Obligation) : Obligation :=
  let idx := (candidates g).filter fun a => valueIndex a && Choice.integer p g.binders a
  let added := idx.flatMap fun i => g.hyps.filterMap (specialize i)
  {g with hyps := g.hyps ++ added.take 16}

def prep (p : Schema.Program) (g : Obligation) : Obligation :=
  let h := Fields.peel (Fields.peel (Fields.peel (assumeIndex g)))
  Contextual.norm (augment p h)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation} {x t u : Term}

theorem valued (yes : valueIndex x = true) :
    x.sem p ρ = (x.val p ρ,False) := by
  unfold valueIndex at yes
  split at yes <;> first | rfl | contradiction

theorem instanceAt (given : t.holds p ρ) (index : valueIndex x = true)
    (typed : Fit p false .MathInt (x.val p ρ))
    (made : specialize x t = some u) : u.holds p ρ := by
  unfold specialize at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i i ty b type
  subst ty
  unfold Term.holds
  rw [replaced made (ρ := ρ) (fun _ _ _ => rfl) (valued index)]
  exact given _ typed

theorem augmented (ok : (augment p g).Valid p) : g.Valid p := by
  intro ρ typed hyps
  apply ok ρ typed
  intro t mem
  rcases List.mem_append.mp mem with old | added
  · exact hyps _ old
  obtain ⟨a,selected,later⟩ := List.mem_flatMap.mp (List.mem_of_mem_take added)
  obtain ⟨seen,index⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp selected).2
  obtain ⟨h,known,made⟩ := List.mem_filterMap.mp later
  exact instanceAt (hyps _ known) seen (Choice.typed typed index) made

theorem prepared (ok : (prep p g).Valid p) : g.Valid p :=
  arbitrary (Fields.restored (Fields.restored (Fields.restored
    (augmented (Contextual.normalized ok)))))

end Receipts.Indexed

#print axioms Receipts.Indexed.valued
#print axioms Receipts.Indexed.instanceAt
#print axioms Receipts.Indexed.augmented
#print axioms Receipts.Indexed.prepared
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
