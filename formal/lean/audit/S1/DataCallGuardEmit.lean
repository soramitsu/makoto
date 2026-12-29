import DataCallGuardPlan

/-! Translate each selected call with both the declared type facts
    and any extra fact supplied by the checked structural traversal. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open Scan (needed clausesFor declarations questions)

def emit (p : Program) (caller : Nat) (extra : List Term) (x : Stmt) : Option (List Site) :=
  match x.kind with
  | .Call _ (.Fn target) xs _ => do
    let f ← p.fns[caller]?
    let g ← p.fns[target]?
    if needed g xs then
      let σ := symbols p f (typeFacts p f ++ extra)
      let claims ← generate f σ xs
      let required ← clausesFor p f g σ xs
      return [{caller,site := x.site,target,args := xs,sym := σ,rows := claims,vector := vector f,required}]
    else return []
  | _ => some []

structure Yields [Meaning] (p : Program) (dest : List Site → Prop) (out : List Site) : Prop where
  covers : ∀ sites, out ⊆ sites → dest sites
  checked : ∀ a ∈ out, (∀ q ∈ questions a, q.Valid p) → Checked a p

variable [Meaning] {p : Program} {i : Nat} {extra : List Term} {x : Stmt}
    {out : List Site}

theorem yielded (decl : declarations p) (made : emit p i extra x = some out) :
    Yields p (fun sites => Covers p sites i extra x) out := by
  constructor
  · intro sites part dst j xs ghosts f g call caller target need
    have keep : needed g xs = true := by
      simp only [needed,Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,Option.any_eq_true]
      exact need
    simp only [emit,call,caller,target,Option.bind_eq_bind,Option.bind_some,keep,if_true,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨_,_,_,_,rfl⟩ := made
    exact ⟨_,part (List.mem_singleton_self _),rfl,rfl,rfl,rfl,rfl⟩
  · intro a mem valid
    unfold emit at made
    split at made
    · rename_i dst j xs ghosts _
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at made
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
    · cases made; contradiction

#print axioms yielded
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
