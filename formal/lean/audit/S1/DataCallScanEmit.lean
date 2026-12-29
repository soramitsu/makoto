import DataCallArrayFacts

/-! Generate a call's logical preconditions without any trace inputs.
    The separate declaration check ties heap obligations to the
    parameter and requires lists in the decoded package. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

def needed (g : Func) (xs : List Arg) : Bool :=
  !(duties xs).isEmpty || (opOf g).any demands

def clausesFor (p : Program) (f g : Func) (σ : Sym) (xs : List Arg) : Option (List Term) :=
  match opOf g with
  | none => some []
  | some op => if demands op then rows p f g σ (vector f) op xs else some []

def emit (p : Program) (caller site target : Nat) (xs : List Arg) : Option (List Site) := do
  let f ← p.fns[caller]?
  let g ← p.fns[target]?
  if needed g xs then
    let σ := symbols p f (typeFacts p f)
    let claims ← generate f σ xs
    let required ← clausesFor p f g σ xs
    return [{caller,site,target,args := xs,sym := σ,rows := claims,vector := vector f,required}]
  else return []

def declarations (p : Program) : Prop :=
  ∀ (i : Nat) g op, p.fns[i]? = some g → opOf g = some op → demands op = true →
    ∃ ty spelling row, Heap.Contracts.record ty spelling op = some row ∧
      row.params = g.params ∧ row.requires = g.requires

def questions (a : Site) : List Obligation :=
  (a.rows ++ a.required).map (a.sym.raise a.site .precondition)

variable [Meaning] {p : Program} {f g : Func} {i j k : Nat} {xs : List Arg}
    {out : List Site} {a : Site}

omit [Meaning] in
theorem covers (caller : p.fns[i]? = some f) (target : p.fns[j]? = some g)
    (need : duties xs ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true)
    (made : emit p i k j xs = some out) :
    ∃ a ∈ out, a.caller = i ∧ a.site = k ∧ a.target = j ∧ a.args = xs ∧
      a.sym.facts = typeFacts p f := by
  have keep : needed g xs = true := by
    simp only [needed,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,Option.any_eq_true]
    exact need
  simp only [emit,caller,target,Option.bind_eq_bind,Option.bind_some,keep,if_true,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,_,_,rfl⟩ := made
  exact ⟨_,List.mem_singleton_self _,rfl,rfl,rfl,rfl,rfl⟩

theorem certified (decl : declarations p) (made : emit p i k j xs = some out)
    (mem : a ∈ out) (valid : ∀ q ∈ questions a, q.Valid p) : Checked a p := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
  obtain ⟨f,caller,g,target,step⟩ := made
  split at step
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨claims,formed,required,pre,rfl⟩ := step
    cases List.mem_singleton.mp mem
    refine ⟨⟨⟨f,caller,formed,?_⟩,f,g,caller,target,?_⟩,?_⟩
    · intro ρ fit facts r hit
      exact valid _ (List.mem_map.mpr ⟨r,List.mem_append_left _ hit,rfl⟩) ρ fit facts
    · intro op tag demand
      simp only [clausesFor,tag,demand,if_true] at pre
      refine ⟨decl j g op target tag demand,pre,?_⟩
      intro r hit
      exact valid _ (List.mem_map.mpr ⟨r,List.mem_append_right _ hit,rfl⟩)
    · intro h atH
      cases Option.some.inj (caller.symm.trans atH)
      exact ⟨rfl,rfl⟩
  · cases step; contradiction

#print axioms covers
#print axioms certified
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
