import DataErasedTableRun
import DataGoalReturn

/-! The checked runtime table has projected bodies. Regenerate each
    obligation from its full original code at the same table position.
    Only the runtime lookup receives the projected body. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- The obligations in the order of the walk. -/
def build (p : Program) (f : Func) (code : Block) (fuel : Nat) : Option (List Obligation) := do
  guard (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode ≠ .Ghost))
  guard (f.params.length ≤ f.locals.length ∧ f.contractCases = [] ∧ f.traitContract.isNone ∧ f.intrinsic.isNone)
  let first ← contract p f
  let σ ← start p f
  let (_,pre) ← suppose p σ.cur none f.requires σ
  let o ← block p f σ.cur fuel code f.params.length
    (List.replicate f.params.length 1 ++ List.replicate (f.locals.length - f.params.length) 0) pre
  guard (o.next.isNone && o.exits.isEmpty)
  let all := first ++ o.goals
  guard (all.all (·.closed p))
  return all

/-- The obligations of a function with a body. -/
def questions (p : Program) (f : Func) (code : Block) (fuel : Nat) : Option (List Obligation) :=
  (build p f code fuel).map (·.mergeSort Obligation.before)

variable [Meaning] {p : Program} {f : Func} {args : List Value} {gs : List Obligation}
    {s : Store} {fuel n : Nat}

/-- Every run from admissible arguments, in either logic. -/
theorem followsCode {Q : Store → Value → Prop} (L : Logic p f Q) {code : Block} (made : questions p f code fuel = some gs)
    (valid : ∀ g ∈ gs, L.tot = true ∨ g.cls ≠ .termination → g.Valid p) (finite : L.tot = true → f.mayDiverge = false)
    (good : Suits p f args) (pre : Requires p f args) (post : ∀ t v, Promises p f args t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs) (within : ∀ i ∈ calleesIn code, L.may i)
    (shape : typed p f s = true) (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    L.Go n [.block (machine.start (code.map slotOf))] s := by
  obtain ⟨all,made',rfl⟩ := Option.map_eq_some_iff.mp made
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at made'
  obtain ⟨_,_,_,⟨_,_⟩,one,_,σ,begin',⟨_,pre'⟩,supp,o,formed,_,ended,_,closed,rfl⟩ := made'
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at ended
  obtain ⟨h,past⟩ := starts' begin' good pre.1 shape first
  have pasts : ∀ ρ, Agree f.params.length (seed p args) ρ → Past p σ.cur (inputs args) ρ := by
    intro ρ same l a at'
    obtain ⟨d,decl,lt,rfl⟩ := starting begin' (l := l) (a := a) (by rw [at']; rfl)
    rw [← past l _ at']
    exact (Term.sameVal (by simp [Term.low,lt]) same).symm
  have sound : Sound p L.tot o.goals := by
    intro g inside kind
    have member : g ∈ one ++ o.goals := List.mem_append_right _ inside
    exact Obligation.good (List.all_eq_true.mp closed g member) (valid g ((List.mergeSort_perm _ _).mem_iff.mpr member) kind)
  obtain ⟨facts,same⟩ := supposed (ρ := seed p args) supp h.facts fun c inside t shown => by
    have right := renders c.prop (v := ⟨inputs args,inputs args,.unit,fun _ => .unit⟩)
      ⟨fun l t => past l t,fun l t => past l t,fun t eq => by simp [Sym.env] at eq,fun i t eq => by simp [Sym.env] at eq⟩ shown
    simp only [Right,if_true] at right
    exact right.mpr (pre.2 c inside)
  refine Interleaved.every finite post falls code within _ _ pre' o f.params.length (seed p args) formed sound ⟨Nat.le_refl _,pasts⟩ _ (machine.init (code.map slotOf)) n s []
    ⟨_,.refl,h.fine,facts,by rw [same]; exact h.sim,shape,by rw [same]; exact h.long⟩ fun n' _ => ⟨fun τ eq => ?_,fun x inside => ?_⟩
  · rw [ended.1] at eq; contradiction
  · rw [ended.2] at inside; contradiction

#print axioms followsCode
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
