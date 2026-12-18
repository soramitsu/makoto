import MutLinks

/-! Soundness of modular calls, including unit-returning procedures.
A precondition is raised on the original path. Postconditions use the
saved actuals for old expressions and returned symbols for loaned words. -/
namespace Makoto.S1.Mutable
open Bridge Emit Owned

def summarize (g : Fn) (args : List Actual) (dst : Option Nat) (xs ports : Scope)
    (p : Cursor) : Option Cursor := do
  let facts ← g.base.ensures.mapM (expr (pair xs (current g xs ports)) (reply g ports))
  let eqs ← (links args dst).mapM (equation p.path.vars ports)
  return p.learn (facts ++ eqs)

def symbols (p : Cursor) (site : Nat) (args : List Actual) (dst : Option Nat) :=
  expose (p,fun _ => none) (names site args dst)

def after (f g : Fn) (site : Nat) (args : List Actual) (dst : Option Nat) (xs : Scope)
    (p : Cursor) : Option Cursor := do
  let b := symbols p site args dst
  let q ← (targets args dst).foldlM (renew f) b.1
  summarize g args dst xs b.2 q

def call (ds : Table) (id : Nat) (f : Fn) (site : Nat) (dst : Option Nat)
    (j : Nat) (args : List Actual) (p : Cursor) : Option Cursor := do
  let .proc g ← ds[j]? | none
  if level ds j < level ds id ∧ legal f.mutable g.params args dst = true ∧
      g.base.arity = g.params.length ∧ dst.isSome = g.result.isSome ∧
      dst.all (fun i => decide (f.params.length ≤ i)) = true ∧ (argsOf args).all wordArg = true then
    let ts ← (argsOf args).mapM (argument p.path)
    let xs : Scope := fun i => ts[i]?
    let reqs ← g.base.requires.mapM (expr xs none)
    let u := bundle p f.base site "precondition" reqs false
    let q ← after f g site args dst xs p
    return {q with supply := {q.supply with raised := u.supply.raised}}
  else none

variable {ds : Table} {id site j : Nat} {f g : Fn} {args : List Actual} {dst : Option Nat}
    {p q : Cursor} {s old out : State} {ρ : Env} {v : Int} {xs ports entry : Scope}

theorem summarize_sound (loans : legal f.mutable g.params args dst = true)
    (returned : post g (actual s (argsOf args)) out v)
    (params : Vars xs (actual s (argsOf args)) ρ) (b : Bound xs p.path.decls.length)
    (vals : Vars ports (outputs out v) ρ) (bound : Bound ports p.path.decls.length)
    (h : Context f old entry p (resume args dst s out v) ρ)
    (done : summarize g args dst xs ports p = some q) :
    Context f old entry q (resume args dst s out v) ρ := by
  simp only [summarize,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at done
  obtain ⟨facts,read,eqs,linksOK,rfl⟩ := done
  obtain ⟨holds,sc⟩ := effects_sound params b vals bound returned read
  have eq := equations_sound loans returned h.scope h.real vals bound linksOK
  refine ⟨h.frame,learn_scoped h.scope ?_,⟨h.real.1,?_,h.real.2.2⟩,h.saved,h.bound⟩
  · intro t m
    exact (List.mem_append.mp m).elim (sc _) fun hit => (eq t hit).2
  · intro t m
    rcases List.mem_append.mp m with prior | new
    · exact h.real.2.1 _ prior
    exact (List.mem_append.mp new).elim (holds _) fun hit => (eq t hit).1

theorem after_sound (loans : legal f.mutable g.params args dst = true)
    (dest : ∀ i, dst = some i → f.params.length ≤ i)
    (returned : post g (actual s (argsOf args)) out v)
    (params : Vars xs (actual s (argsOf args)) ρ) (b : Bound xs p.path.decls.length)
    (h : Context f old entry p s ρ)
    (done : after f g site args dst xs p = some q) :
    ∃ σ, Context f old entry q (resume args dst s out v) σ := by
  simp only [after,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨r,alloc,ok⟩ := done
  have initial : Linked s (outputs out v) (p,fun _ => none) ρ :=
    ⟨h.scope,h.real,by simp [Bound],by simp [Vars]⟩
  obtain ⟨σ,ext,scope,real,bound,vals⟩ :=
    expose_sound initial (outputs_ready (site := site) loans returned)
  obtain ⟨θ,more,sc,fresh⟩ := renew_all scope real (targets_live (s := s) loans returned)
    (fun _ off => targets_frame off) alloc
  have later := ext.trans more
  have ctx : Context f old entry r (resume args dst s out v) θ :=
    h.advance (h.frame.resume returned loans dest) sc fresh later.1 later.2
  exact ⟨θ,summarize_sound loans returned (params.stable b later.2) (b.mono later.1)
    (vals.stable bound more.2) (bound.mono more.1) ctx ok⟩


theorem call_sound : Models ds id f (.call site dst j args) (call ds id f site dst j args) := by
  intro p q done valid
  cases target : ds[j]? with
  | none => simp [call,target] at done
  | some callee =>
    cases callee with
    | builtin | main => simp [call,target] at done
    | proc g =>
      simp only [call,target,Option.bind_eq_bind,Option.bind_some] at done
      split at done
      case isFalse => contradiction
      rename_i checks
      obtain ⟨lower,loans,arity,_,dest,words⟩ := checks
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
      obtain ⟨ts,parsed,reqs,compiled,r,next,rfl⟩ := done
      have raised : Proved (bundle p f.base site "precondition" reqs false).supply := valid
      refine ⟨bundle_prior raised,?_⟩
      intro old s entry ρ Q h cont
      have all : ∀ a ∈ argsOf args, initialized s a = true ∧ wf (read s a) := by
        intro a m
        obtain ⟨t,eq⟩ := (each_of_map parsed).1 a m
        exact ⟨(argument_value h.real eq).1,h.word (List.all_eq_true.mp words a m) eq⟩
      have ready : ∀ a ∈ args, initialized s a.value = true :=
        fun a m => (all _ (List.mem_map.mpr ⟨a,m,rfl⟩)).1
      have params : Vars (fun i => ts[i]?) (actual s (argsOf args)) ρ :=
        arguments_sound h.real (fun a m => (all a m).2) parsed
      have adm : pre g.base (actual s (argsOf args)) := by
        refine ⟨_,rfl,?_,?_,?_⟩
        · simp [argsOf,arity,Owned.length_eq loans]
        · intro x m
          obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
          exact (all a mem).2
        · exact (expr_list (v := none) params (by simp) compiled).mpr
            (bundle_holds raised h.real.1 h.real.2.1)
      have prepared := (prepare_iff (s := s) (entry := actual s (argsOf args))
        (held := paused args s) loans).mpr ⟨ready,rfl,rfl⟩
      have lookup : (program ds).lookup j = function j g := by simp [program,target]
      have value : incoming args s = actual s (argsOf args) := by simp [incoming,prepared]
      rw [code]
      apply enabled_wp
      · simp [prepared]
      rw [wp,lookup,value]
      refine ⟨adm,fun _ => ⟨rfl,lower⟩,?_⟩
      intro out v returned
      change post g (actual s (argsOf args)) out v at returned
      obtain ⟨start,_,finish,_⟩ := transfer loans ready
        (fun k _ m => returned.1.live k (edit_ok loans m).1) v
      have resumed : outgoing args dst s out v = resume args dst s out v := by
        simp [outgoing,start,finish]
      have localDst : ∀ i, dst = some i → f.params.length ≤ i := by
        rintro i rfl
        simpa using dest
      obtain ⟨σ,ctx⟩ := after_sound loans localDst returned params
        (arguments_scoped h.scope parsed (Nat.le_refl _)) h next
      rw [resumed]
      exact cont _ σ ⟨ctx.frame,ctx.scope,ctx.real,ctx.saved,ctx.bound⟩

end Makoto.S1.Mutable
