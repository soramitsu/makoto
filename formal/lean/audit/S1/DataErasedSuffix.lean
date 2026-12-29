import DataErasedPrefix

/-! The static check on the executable suffix supplies the entry
    invariant even though the old checker refuses the proof steps.
    Both the original function and the executable projection must
    pass the ordinary block analysis for the suffix. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def executable (p : Program) (f : Func) (code : Block) : Bool :=
  Static.function p {f with body := some code} &&
    match Static.block p f code (Static.begin f) with
    | some ⟨none,[]⟩ => true
    | _ => false

variable {p : Program} {f : Func} {args : List Value} {code : Block}

structure Start (p : Program) (f : Func) (args : List Value) (code : Block) : Prop where
  closed : Static.Closed p f
  plain : ∀ q ∈ f.params, q.mode ≠ .RefMut
  ready : init p f args = some (loaded f args)
  shape : typed p f (loaded f args) = true
  enters : ∀ {c : Config Window} {w : Window}, c.live.stack = [.block w] → c.saved = [] →
      machine.rest w = code → Static.Inv p f c (loaded f args)

theorem startReady [Meaning] (ok : executable p f code = true) (good : Static.Admissible p f args) :
    Start p f args code := by
  obtain ⟨fine,stmt⟩ := Bool.and_eq_true_iff.mp ok
  let erased := {f with body := some code}
  have fine : Static.function p erased = true := fine
  have adm : Static.Admissible p erased args := ⟨good.count,good.typed,good.live,good.distinct⟩
  have ok := Static.closedOf fine
  have closed : Static.Closed p f := ⟨ok.locals,ok.ret⟩
  have m := Static.startsModels fine adm
  have inv : Static.Models p f (Static.begin f) (loaded f args) :=
    ⟨m.size,m.typed,m.full,m.none,m.clean,m.fact,m.index⟩
  refine ⟨closed,valuesOf (f := erased) fine,Static.ready (f := erased) fine adm,Static.shaped closed inv,?_⟩
  intro c w at' alone pos
  refine ⟨alone,_,inv,?_⟩
  rw [at']
  change Static.Flows p f (machine.rest w) (Static.begin f) _
  rw [pos]
  split at stmt <;> try contradiction
  exact ⟨_,by assumption,by simp [Static.Fine]⟩

#print axioms startReady

variable [Meaning] {p : Program} {f : Func} {args : List Value} {gs : List Obligation}
    {s : Store} {fuel n : Nat}

/-- Start the runtime cursor after an erased prefix, retaining its symbolic facts. -/
theorem suffix {Q : Store → Value → Prop} (L : Logic p f Q) {code proofs : Block} {w : Window}
    (made : goals p f fuel = some gs) (body : f.body = some (proofs ++ code))
    (only : proofs.all ghost = true) (pos : machine.rest w = code)
    (valid : ∀ g ∈ gs, L.tot = true ∨ g.cls ≠ .termination → g.Valid p) (finite : L.tot = true → f.mayDiverge = false)
    (good : Suits p f args) (pre : Requires p f args) (post : ∀ t v, Promises p f args t v → Q t v)
    (falls : ∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs) (within : ∀ i ∈ calleesIn code, L.may i)
    (shape : typed p f s = true) (first : s.locals = args ++ List.replicate (f.locals.length - args.length) empty) :
    L.Go n [.block w] s := by
  obtain ⟨all,made',rfl⟩ := Option.map_eq_some_iff.mp made
  simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at made'
  obtain ⟨_,_,_,⟨_,_⟩,code',body',one,_,σ,begin',⟨_,pre'⟩,supp,o,made,_,ended,_,closed,rfl⟩ := made'
  rw [body] at body'; cases body'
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
  refine reduced only (every finite post falls code within) _ _ pre' o f.params.length (seed p args) made sound ⟨Nat.le_refl _,pasts⟩ _ pos n s []
    ⟨_,.refl,h.fine,facts,by rw [same]; exact h.sim,shape,by rw [same]; exact h.long⟩ fun n' _ => ⟨fun τ eq => ?_,fun x inside => ?_⟩
  · rw [ended.1] at eq; contradiction
  · rw [ended.2] at inside; contradiction

#print axioms suffix
end Makoto.S1.Raw.Full.Goal.Erased
