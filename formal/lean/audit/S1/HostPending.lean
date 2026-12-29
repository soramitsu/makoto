import HostSymbolicWP
import DataGoalSound

/-! On a normal exit, a later valuation respecting the incoming
    variables must justify the caller's remaining block. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning]

def Pending (p : Schema.Program) (f : Func) (args : List Full.Value) (code : Block)
    (s : Store) (R : Store → Prop) :=
  ∃ entry n vers σ o ρ ℓ,
    HostQuestions.block p f entry none code n vers σ = some o ∧
    Sound p true o.goals ∧ Holds p f ℓ ρ σ s ∧ Base p entry (Goal.inputs args) n ρ n ∧
    (∀ τ, o.next = some τ → ∀ t ρ', Agree n ρ ρ' → Holds p f ℓ ρ' τ t → R t)

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {s : Store}
  {code : Block} {R : Store → Prop}

theorem Pending.leave (h : Pending p f args [] s R) : R s := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,gen,_,model,_,resume⟩ := h
  rw [HostQuestions.block,Option.some.injEq] at gen
  cases gen
  exact resume σ rfl s ρ .refl model

theorem initialPending {rows : List Obligation}
    (made : HostQuestions.walk p f none = some rows) (body : f.body = some code)
    (valid : ∀ g ∈ rows, g.Valid p)
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args)
    (initial : Calls.prepare p f args = some s) : Pending p f args code s (fun _ => False) := by
  simp only [HostQuestions.walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,_,_,actual,found,one,_,σ,beginning,⟨_,state⟩,supp,x,gen,_,ended,_,closed,rfl⟩ := made
  rw [body] at found
  cases found
  obtain ⟨locals,_,_,_,_,typed⟩ := Calls.prepared initial
  obtain ⟨start,past⟩ := starts' beginning (suits good) pre.1 typed (congrArg Store.locals locals)
  obtain ⟨facts,same⟩ := supposed (ρ := seed p args) supp start.facts fun c inside z shown => by
    have right := renders c.prop (v := ⟨Goal.inputs args,Goal.inputs args,.unit,fun _ => .unit⟩)
      ⟨fun l t => past l t,fun l t => past l t,fun t eq => by simp [Sym.env] at eq,
        fun i t eq => by simp [Sym.env] at eq⟩ shown
    simp only [Right,if_true] at right
    exact right.mpr (pre.2 c inside)
  have model : Holds p f (fun l => (Goal.inputs args l).children.length) (seed p args) state s :=
    ⟨start.fine,facts,by rw [same]; exact start.sim,typed,by rw [same]; exact start.long⟩
  have sound : Sound p true x.goals := by
    intro g inside _
    have member : g ∈ one ++ x.goals := List.mem_append_right _ inside
    exact Obligation.good (List.all_eq_true.mp closed g member) (valid g member)

  refine ⟨_,_,_,_,_,_,_,gen,sound,model,⟨Nat.le_refl _,?_⟩,?_⟩
  · intro ρ' agrees l v at'
    obtain ⟨d,_,lt,rfl⟩ := starting beginning (l := l) (a := v) (by rw [at']; rfl)
    rw [← past l _ at']
    exact (Term.sameVal (by simp [Term.low,lt]) agrees).symm

  · intro τ eq
    simp [eq] at ended

end Makoto.S1.HostLive.StaticFlow.Wrapper
