namespace Norito.Release.Acyclic
open Norito.Release.Bounds Norito.Release.AcyclicDomains

-- The validator's entry contract admits every u64 argument triple. Additional
-- direct calls to that same entry reuse its universal Run witness.
def contractSite (p : Nat) := if extraUtfSites.contains p then utfSite else p

def agrees (v : Nat × Nat × Nat) :=
  accepted (contractSite v.1) && target (contractSite v.1) == v.2.1 && uniformLimit (contractSite v.1) == v.2.2

theorem allSitesAgree : siteLimits.all agrees = true := by decide +kernel

theorem matched {p d cap : Nat} (found : lookupLimit p d = some cap) :
    accepted (contractSite p) = true ∧ target (contractSite p) = d ∧ uniformLimit (contractSite p) = cap := by
  unfold lookupLimit at found
  cases h : siteLimits.find? (fun (a,b,_) => a == p && b == d) with
  | none => simp [h] at found
  | some v =>
    obtain ⟨a,b,c⟩ := v
    have pair := List.find?_some h
    simp only [Bool.and_eq_true,beq_iff_eq] at pair
    obtain ⟨rfl,rfl⟩ := pair
    simp only [h,Option.map_some,Option.some.injEq] at found
    subst cap
    have agree := (List.all_eq_true.mp allSitesAgree) _ (List.mem_of_find?_eq_some h)
    simp only [agrees,Bool.and_eq_true,beq_iff_eq] at agree
    exact ⟨agree.1.1,agree.1.2,agree.2⟩

abbrev Arguments := List Nat → Nat → Witness

def nativeLeaf (args : Arguments) (h : List Nat) (pc dst n : Nat) : Prop :=
  target (contractSite pc) = dst ∧ Leaf (contractSite pc) (args h pc) n

theorem entryReturns (args : Arguments) (pick : List Nat → Nat → Bool)
    (admitted : ∀ h p, accepted (contractSite p) = true → Typed (contractSite p) (args h p))
    {pc cap} (within : (pc,cap) ∈ entryBounds) :
    ∃ n, Returns linked pick (nativeLeaf args) [] pc n ∧ n ≤ cap := by
  have info := List.all_eq_true.mp entryCosts _ within
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at info
  have lift (h : List Nat) (p d b : Nat) (site : lookupLimit p d = some b) : ∃ n, nativeLeaf args h p d n ∧ n ≤ b := by
    obtain ⟨active,dst,maximum⟩ := matched site
    obtain ⟨n,done,bounded⟩ := leafFinishes _ _ active (admitted h p active)
    exact (show ∃ n, nativeLeaf args h p d n ∧ n ≤ b from
      ⟨n,⟨dst,done⟩,maximum ▸ Nat.le_trans bounded (limit_le_uniform _ _)⟩)
  simpa only [← info.2,linked] using composed ranked pick (nativeLeaf args) lift [] pc (info.2 ▸ info.1)

-- Extend a partial record of actual invocations by arbitrary legal arguments
-- at untaken sites. On every reached call the actual machine arguments survive
-- unchanged, by modeTyped over the producer's linked register transfers.
def admittedWitness (p : Nat) (w : Witness) : Witness :=
  if p = utfSite ∨ canonical w.mode = true then w else {w with mode := 0}

theorem witnessTyped (p : Nat) (w : Witness) : Typed p (admittedWitness p w) := by
  unfold admittedWitness Typed
  split
  · rename_i yes
    intro diff
    exact yes.resolve_left diff
  · intro _
    change canonical 0 = true
    decide +kernel

theorem actualWitness (p : Nat) (w : Witness) (reach : LiveMode p w) : admittedWitness p w = w := by
  have typed := modeTyped p w reach
  by_cases h : p = utfSite
  · simp [admittedWitness,h]
  · simp [admittedWitness,typed h]

theorem allEntryReturns (args : Arguments) (pick : List Nat → Nat → Bool) {pc cap} (within : (pc,cap) ∈ entryBounds) :
    ∃ n, Returns linked pick (nativeLeaf (fun h p => admittedWitness (contractSite p) (args h p))) [] pc n ∧ n ≤ cap :=
  entryReturns _ pick (fun h p _ => witnessTyped _ (args h p)) within

end Norito.Release.Acyclic
#print axioms Norito.Release.Acyclic.entryReturns
#print axioms Norito.Release.Acyclic.allEntryReturns
#print axioms Norito.Release.Acyclic.actualWitness
