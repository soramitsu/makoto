import DataCallGuardBytes

/-! Collect every call in the children of a control statement in source
    order. A caller can use the comparison after a join or on the next
    iteration only if every child has a preserving derivation. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def armFamily (below : Block → Option Block) : List Block → Option Block
  | [] => some []
  | arm :: rest => do
    let first ← below arm
    let later ← armFamily below rest
    return first ++ later

def armLine (p : Program) (i j : Nat) (below : Block → Option Block) : Block → Option Block
  | [] => some []
  | ⟨.Call dst (.Fn k) xs gs,site,span⟩ :: rest =>
    if protects p i j dst k xs then
      (armLine p i j below rest).map (⟨.Call dst (.Fn k) xs gs,site,span⟩ :: ·)
    else none
  | ⟨.Let h value,_,_⟩ :: rest =>
    if i ≠ h ∧ j ≠ h ∧ unchanged value = true then armLine p i j below rest else none
  | ⟨.If (.Copy _) yes no,_,_⟩ :: rest => do
    let left ← below yes
    let right ← below no
    let tail ← armLine p i j below rest
    return left ++ right ++ tail
  | x :: rest =>
    if transfers i j x.kind then do
      let head ← armFamily below (children x.kind)
      let tail ← armLine p i j below rest
      return head ++ tail
    else none

/-- Use the enclosing scan depth for nested control statements. Straight
    sequences are traversed structurally, without spending branch depth. -/
def armCalls (p : Program) (i j : Nat) : Nat → Block → Option Block
  | 0,_ => none
  | depth+1,arm => armLine p i j (armCalls p i j depth) arm

variable {p : Program} {i j fid : Nat} {sites : List Site}

theorem familySound {below : Block → Option Block}
    (valid : ∀ {arm calls}, below arm = some calls →
      (∀ x ∈ calls, Covers p sites fid [claim i j] x) →
      Code p sites fid (.unequal i j true) arm)
    {arms : List Block} {calls : Block} (scan : armFamily below arms = some calls)
    (covered : ∀ x ∈ calls, Covers p sites fid [claim i j] x) :
    ∀ arm ∈ arms, Code p sites fid (.unequal i j true) arm := by
  induction arms generalizing calls with
  | nil => simp
  | cons arm rest ih =>
    simp only [armFamily,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
      at scan
    obtain ⟨_,first,_,later,rfl⟩ := scan
    obtain ⟨left,right⟩ := List.forall_mem_append.mp covered
    exact List.forall_mem_cons.mpr ⟨valid first left, ih later right⟩

theorem lineSound {below : Block → Option Block}
    (valid : ∀ {arm calls}, below arm = some calls →
      (∀ x ∈ calls, Covers p sites fid [claim i j] x) →
      Code p sites fid (.unequal i j true) arm)
    {arm calls : Block} (scan : armLine p i j below arm = some calls)
    (words : ∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j)
    (covered : ∀ x ∈ calls, Covers p sites fid [claim i j] x) :
    Code p sites fid (.unequal i j true) arm := by
  unfold armLine at scan
  split at scan
  · exact .crossNil
  · split at scan
    · rename_i stable
      obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp scan
      exact .carry stable words (covered _ (.head _))
        (lineSound valid found words fun x hit => covered x (List.mem_cons_of_mem _ hit))
    contradiction
  · split at scan
    · rename_i safe
      exact .keep safe.1 safe.2.1 safe.2.2 (lineSound valid scan words covered)
    contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at scan
    obtain ⟨_,left,_,right,_,rest,rfl⟩ := scan
    simp only [List.forall_mem_append] at covered
    exact .fork (valid left covered.1.1) (valid right covered.1.2)
      (lineSound valid rest words covered.2)
  · split at scan
    · rename_i ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at scan
      obtain ⟨_,branches,_,rest,rfl⟩ := scan
      obtain ⟨acts,more⟩ := List.forall_mem_append.mp covered
      exact .control ok (familySound valid branches acts) (lineSound valid rest words more)
    contradiction

theorem armSound {depth : Nat} {arm calls : Block} (scan : armCalls p i j depth arm = some calls)
    (words : ∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j)
    (covered : ∀ x ∈ calls, Covers p sites fid [claim i j] x) :
    Code p sites fid (.unequal i j true) arm := by
  induction depth generalizing arm calls with
  | zero => contradiction
  | succ n ih => exact lineSound (fun found ok => ih found ok) scan words covered

#print axioms familySound
#print axioms lineSound
#print axioms armSound
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
