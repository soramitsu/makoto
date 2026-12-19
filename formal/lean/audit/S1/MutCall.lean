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

-- Only the supply carries the newly raised preconditions. The path is
-- still the one before the call. In particular a reference might have
-- changed since entry, so the original tuple must read the saved scope.
def callOrderGoals (ds : Table) (id j : Nat) (f : Fn) (site : Nat) (entry xs : Scope)
    (p : Cursor) (prior : Supply) : Option Supply := do
  if j = id then
    let rank ← f.base.rank
    guard (!rank.isEmpty && rank.all (Total.readsArgs f.base.arity))
    let before ← rank.mapM (expr entry none)
    let now ← rank.mapM (expr xs none)
    return ((Cursor.mk p.path prior).raise f.base site "termination" (Tuple.descent now before)).supply
  else if level ds j < level ds id then some prior else none

def call (ds : Table) (id : Nat) (f : Fn) (site : Nat) (dst : Option Nat)
    (j : Nat) (args : List Actual) (entry : Scope) (p : Cursor) : Option Cursor := do
  let .proc g ← ds[j]? | none
  if legal f.mutable g.params args dst = true ∧
      g.base.arity = g.params.length ∧ dst.isSome = g.returnsWord ∧
      (links args dst).all (fun link => kind f.base link.1 == some false) = true ∧
      dst.all (fun i => decide (f.params.length ≤ i)) = true ∧ (argsOf args).all wordArg = true then
    let ts ← (argsOf args).mapM (argument p.path)
    let xs : Scope := fun i => ts[i]?
    let reqs ← g.base.requires.mapM (expr xs none)
    let u := bundle p f.base site "precondition" reqs false
    let w ← callOrderGoals ds id j f site entry xs p u.supply
    let q ← after f g site args dst xs p
    return {q with supply := {q.supply with raised := w.raised}}
  else none

variable {ds : Table} {id site j : Nat} {f g : Fn} {args : List Actual} {dst : Option Nat}
    {p q : Cursor} {s old out : State} {ρ : Env} {v : Int} {xs ports entry : Scope}

theorem call_order {prior w : Supply} (member : ds[id]? = some (.proc f))
    (done : callOrderGoals ds id j f site entry xs p prior = some w) (ok : Proved w) :
    Proved prior ∧ ∀ {old t : State} {ρ : Env}, Vars entry old ρ → Vars xs t ρ →
      Fits p.path.decls ρ → Holds p.path.facts ρ → (program ds).order.less (j,t) (id,old) := by
  unfold callOrderGoals at done
  split at done
  · subst j
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨rank,declared,_,_,before,saved,now,actuals,rfl⟩ := done
    simp only [Proved,Cursor.raise,List.map_append,List.map_cons,List.map_nil] at ok
    refine ⟨fun _ m => ok _ (List.mem_append_left _ m),?_⟩
    intro old t ρ original current fit facts
    have goal := ok _ (List.mem_append_right _ List.mem_cons_self) ρ fit facts
    have smaller := ((Tuple.descent_spec _ _ _).mp goal).2
    rw [(rank_sound original saved).2,(rank_sound current actuals).2] at smaller
    apply recursive_call.mpr
    simpa only [ranks,member,declared,Option.getD_some] using smaller
  · split at done
    · rename_i lower
      cases done
      exact ⟨ok,fun _ _ _ _ => earlier_call lower⟩
    · contradiction

theorem target_slots (slots : (links args dst).all (fun e => kind f.base e.1 == some false) = true) :
    ∀ i, dst = some i ∨ (∃ k, (k,i) ∈ edits args) → kind f.base i = some false := by
  intro i hit
  obtain ⟨k,found⟩ : ∃ k, (i,k) ∈ links args dst := by
    rcases hit with rfl | ⟨k,m⟩
    · exact ⟨0,by simp [links]⟩
    · exact ⟨k+1,List.mem_append_left _ (List.mem_map.mpr ⟨(k,i),m,rfl⟩)⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp slots _ found)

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
    (slots : ∀ i, dst = some i ∨ (∃ k, (k,i) ∈ edits args) → kind f.base i = some false)
    (returned : post g (actual s (argsOf args)) out v)
    (params : Vars xs (actual s (argsOf args)) ρ) (b : Bound xs p.path.decls.length)
    (h : Context f old entry p s ρ)
    (done : after f g site args dst xs p = some q) :
    ∃ σ, Context f old entry q (resume args dst s out v) σ ∧ Fresh p q ρ σ := by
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
    h.advance (h.frame.resume returned loans dest slots) sc fresh later.1 later.2
  refine ⟨θ,summarize_sound loans returned (params.stable b later.2) (b.mono later.1)
    (vals.stable bound more.2) (bound.mono more.1) ctx ok,?_⟩
  simp only [summarize,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact later

-- The loop cut can forget just the destination and loaned roots. A
-- successful return initializes each such slot, preserving the rest.
theorem call_effect (_member : ds[id]? = some (.proc f))
    (done : call ds id f site dst j args entry p = some q)
    (ready : (prepare args s).isSome = true)
    (returned : ((program ds).lookup j).post (incoming args s) out v) :
    (∀ i, (s i).isSome → (outgoing args dst s out v i).isSome) ∧
    (∀ i, s i ≠ outgoing args dst s out v i → i ∈ (links args dst).map Prod.fst) := by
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
      have loans := checks.1
      obtain ⟨⟨_,_⟩,prepared⟩ := Option.isSome_iff_exists.mp ready
      have live := ((prepare_iff loans).mp prepared).1
      rw [show (program ds).lookup j = function j g by simp [program,target]] at returned
      change post g (incoming args s) out v at returned
      obtain ⟨start,_,finish,_⟩ := transfer loans live
        (fun k _ m => returned.1.live k (edit_ok loans m).1) v
      have resumed : outgoing args dst s out v = resume args dst s out v := by
        simp [outgoing,start,finish]
      rw [resumed]
      have frame (i : Nat) (off : i ∉ (links args dst).map Prod.fst) :
          resume args dst s out v i = s i := by
        exact (targets_frame (mt targets_mem.mp off)).symm
      refine ⟨?_,fun i diff => Classical.byContradiction fun off => diff (frame i off).symm⟩
      intro i avail
      by_cases hit : i ∈ (links args dst).map Prod.fst
      · exact targets_live loans returned i (targets_mem.mpr hit)
      · exact (frame i hit).symm ▸ avail

theorem call_sound (member : ds[id]? = some (.proc f)) :
    Models ds id f (.call site dst j args) (call ds id f site dst j args) := by
  intro entry p q done valid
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
      obtain ⟨loans,arity,_,slots,dest,words⟩ := checks
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
      obtain ⟨ts,parsed,reqs,compiled,w,checked,r,next,rfl⟩ := done
      obtain ⟨raised,less⟩ := call_order member checked (show Proved w from valid)
      refine ⟨bundle_prior raised,?_⟩
      intro old s ρ Q h cont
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
      refine ⟨adm,fun _ => ⟨rfl,less h.saved params h.real.1 h.real.2.1⟩,?_⟩
      intro out v returned
      change post g (actual s (argsOf args)) out v at returned
      obtain ⟨start,_,finish,_⟩ := transfer loans ready
        (fun k _ m => returned.1.live k (edit_ok loans m).1) v
      have resumed : outgoing args dst s out v = resume args dst s out v := by
        simp [outgoing,start,finish]
      have localDst : ∀ i, dst = some i → f.params.length ≤ i := by
        rintro i rfl
        simpa using dest
      obtain ⟨σ,ctx,ext⟩ := after_sound loans localDst (target_slots slots) returned params
        (arguments_scoped h.scope parsed (Nat.le_refl _)) h next
      rw [resumed]
      exact cont _ σ ⟨ctx.frame,ctx.scope,ctx.real,ctx.saved,ctx.bound⟩ ext.2

namespace CallControls

private def proc : Fn :=
  ⟨⟨"drain",[⟨.source "n" 0,false⟩,⟨.temp 0,true⟩],1,
     [.binary .ge (.reg 0) (.num 0)],[.binary .eq (.reg 0) (.num 0)],.skip,
     some [.reg 0]⟩,[.RefMut],[],.skip,false⟩

private def saved : Scope := fun i => if i = 0 then some (.var 0) else none
private def path : Cursor :=
  { path := { vars := fun i => if i = 0 then some (.var 1) else none
              decls := [("x0_n",.int),("x1_n",.int)]
              facts := [.gt (.var 0) (.int 0),.eq (.var 1) (.sub (.var 0) (.int 1))] }
    supply := { version := fun _ => 2 } }

private def recurse (f : Fn) (entry : Scope) :=
  call [.proc f] 0 f 3 none 0 [⟨.RefMut,.reg 0⟩] entry path

private def goals (entry : Term) : List Goal :=
  [⟨"drain#s3.precondition.1","precondition",path.path.decls,path.path.facts,
    .ge (.var 1) (.int 0)⟩,
   ⟨"drain#s3.termination.1","termination",path.path.decls,path.path.facts,
    .and (.le (.int 0) entry) (.lt (.var 1) entry)⟩]

-- Only x1_n is live at the call. It is compared with x0_n, before the
-- returned word can contribute any new facts to the path.
theorem changed : ∃ q, recurse proc saved = some q ∧
    q.supply.raised.map Prod.snd = goals (.var 0) ∧ Proved q.supply := by
  refine ⟨_,rfl,rfl,?_⟩
  change Valid (goals (.var 0))
  unfold goals path
  flow_valid

theorem lost_snapshot : ∃ q, recurse proc path.path.vars = some q ∧ ¬ Proved q.supply := by
  refine ⟨_,rfl,?_⟩
  change ¬ Valid (goals (.var 1))
  intro valid
  have bad : (0 : Int) = 1 :=
    valid _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun i => if i = 0 then 1 else 0)
      trivial (by simp [Holds,path,Term.holds,Term.val])
  contradiction

theorem malformed :
    recurse {proc with base := {proc.base with rank := none}} saved = none ∧
    recurse {proc with base := {proc.base with rank := some []}} saved = none ∧
    recurse {proc with base := {proc.base with rank := some [.reg 0,.reg 1]}} saved = none ∧
    recurse proc (fun _ => none) = none ∧
    recurse {proc with base := {proc.base with locals := [⟨.source "n" 0,true⟩]}} saved = none ∧
    call [.proc {proc with returnsWord := true}] 0 proc 3 (some 1) 0
      [⟨.RefMut,.reg 0⟩] saved path = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end CallControls
end Makoto.S1.Mutable
