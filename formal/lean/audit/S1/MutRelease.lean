import MutCall
import MutDecode
import MutStore
import FlowExtended

/-! Regeneration and total correctness of a complete table of straight-line
word procedures with loans. Each return checks its contract against both
the initial and the final parameter versions. -/
namespace Makoto.S1.Mutable
open Bridge Emit Owned Windows

def emit (ds : Table) (id : Nat) (f : Fn) : Step → Cursor → Option Cursor
  | .put _ dst a => put f dst a
  | .binary site dst op a b => binary f site dst op a b
  | .check site q => assertion f site q
  | .call site dst j args => call ds id f site dst j args

private def exitResult (p : Cursor) : Option Arg → Option (Option Term)
  | none => some none
  | some a => if wordArg a then some <$> argument p.path a else none

def finishGoals (f : Fn) (entry : Scope) (p : Cursor) : Option Supply := do
  let r ← exitResult p f.result
  let qs ← f.base.ensures.mapM (expr (pair entry p.path.vars) r)
  return (bundle p f.base f.site "postcondition" qs false).supply

def compile (ds : Table) (id : Nat) (f : Fn) (entry : Scope)
    (steps : List Step) (p : Cursor) : Option Supply := do
  let q ← steps.foldlM (fun cur a => emit ds id f a cur) p
  finishGoals f entry q

variable {ds : Table} {id : Nat} {f : Fn} {entry : Scope} {p : Cursor} {w : Supply}
    {inv : Inventory} {bytes : CoreBytes.Bytes}

theorem emit_sound (a : Step) : Models ds id f a (emit ds id f a) := by
  cases a with
  | put => exact put_sound
  | binary => exact binary_sound
  | check => exact assertion_sound
  | call => exact call_sound

theorem finish_sound (done : finishGoals f entry p = some w) (ok : Proved w) :
    Proved p.supply ∧ ∀ {old s ρ}, Context f old entry p s ρ →
      wp (program ds) (id,old) (finish id f) (returns (function id f) old) s := by
  simp only [finishGoals,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨r,ret,qs,compiled,rfl⟩ := done
  refine ⟨bundle_prior ok,?_⟩
  intro old s ρ h
  have goals := bundle_holds ok h.real.1 h.real.2.1
  have args := h.saved.paired h.vars
  cases result : f.result with
  | none =>
    rw [result,exitResult] at ret
    cases ret
    rw [finish,result,wp,returns,function]
    refine ⟨h.frame,by decide,?_⟩
    rw [result]
    exact (expr_list (v := none) args (by simp) compiled).mpr goals
  | some a =>
    rw [result,exitResult] at ret
    split at ret
    case isFalse => contradiction
    rename_i allowed
    obtain ⟨v,assigned,rfl⟩ := Option.map_eq_some_iff.mp ret
    obtain ⟨ready,value⟩ := argument_value h.real assigned
    have safe := h.word allowed assigned
    have known : ∀ t, some v = some t →
        some (read s a) = some (t.val ρ) ∧ wf (t.val ρ) := by
      intro t eq
      cases eq
      rw [value]
      exact ⟨rfl,safe⟩
    rw [finish,result]
    apply enabled_wp ready
    rw [wp,returns,function]
    refine ⟨h.frame,safe,?_⟩
    rw [result]
    exact (expr_list args known compiled).mpr goals

theorem block_sound {steps : List Step}
    (done : compile ds id f entry steps p = some w) (ok : Proved w) :
    Proved p.supply ∧ ∀ {old s ρ}, Context f old entry p s ρ →
      wp (program ds) (id,old) (block id f steps) (returns (function id f) old) s := by
  induction steps generalizing p with
  | nil => exact finish_sound done ok
  | cons a rest ih =>
    simp only [compile,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
    obtain ⟨q,⟨u,step,more⟩,ret⟩ := done
    have tail : compile ds id f entry rest u = some w := by
      simp only [compile,more,Option.bind_eq_bind,Option.bind_some,ret]
    obtain ⟨prior,next⟩ := ih tail
    obtain ⟨before,first⟩ := emit_sound a step prior
    refine ⟨before,?_⟩
    intro old s ρ h
    rw [block,wp]
    exact first h (fun _ _ after => next after)

-- Statement sites increase along each straight-line body. Within a
-- statement the call or return rule already emits rows in source order.
def item (ds : Table) (id : Nat) : Option (List Goal) :=
  match ds[id]? with
  | none => none
  | some .builtin | some .main => some []
  | some (.proc f) =>
    if f.params.length = f.base.arity ∧
        (List.range f.base.arity).all (fun i => kind f.base i == some false) = true then do
      let t ← (List.range f.base.arity).foldlM (fun cur i => write cur f.base i none) ({} : Cursor)
      let reqs ← f.base.requires.mapM (expr t.path.vars none)
      let u ← compile ds id f t.path.vars f.steps (t.learn reqs)
      return u.raised.map Prod.snd
    else none

def generate (ds : Table) : Option (List Goal) := do
  return (← (List.range ds.length).mapM (item ds)).flatten

structure Matches (ds : Table) (inv : Inventory) : Prop where
  raw : generate ds = some inv.goals
  printed : inv.wellFormed = true

theorem Matches.unique {other : Inventory} (a : Matches ds inv) (b : Matches ds other) :
    inv = other :=
  Inventory.unique a.printed b.printed (Option.some.inj (a.raw.symm.trans b.raw))

theorem procedure_goals (matched : Matches ds inv) (valid : Valid inv.goals)
    (member : ds[id]? = some (.proc f)) :
    f.params.length = f.base.arity ∧ (∀ i, i < f.base.arity → kind f.base i = some false) ∧
    ∃ t reqs u,
      (List.range f.base.arity).foldlM (fun cur i => write cur f.base i none) {} = some t ∧
      f.base.requires.mapM (expr t.path.vars none) = some reqs ∧
      compile ds id f t.path.vars f.steps (t.learn reqs) = some u ∧ Proved u := by
  have seen := matched.raw
  simp only [generate,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
    Option.some.injEq] at seen
  obtain ⟨parts,read,eq⟩ := seen
  rw [← eq] at valid
  have mem := List.mem_range.mpr (List.getElem?_eq_some_iff.mp member).choose
  obtain ⟨rows,done,ok⟩ := Extended.selected read mem valid
  simp only [item,member] at done
  split at done
  case isFalse => contradiction
  rename_i legal
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
  obtain ⟨t,init,reqs,compiled,u,body,rfl⟩ := done
  exact ⟨legal.1,fun i hi => beq_iff_eq.mp (List.all_eq_true.mp legal.2 i
    (List.mem_range.mpr hi)),t,reqs,u,init,compiled,body,ok⟩

theorem verified (matched : Matches ds inv) (valid : Valid inv.goals)
    (member : ds[id]? = some (.proc f)) (old : State) (adm : pre f.base old) :
    wp (program ds) (id,old) (function id f).body (returns (function id f) old) old := by
  obtain ⟨arity,params,t,reqs,u,init,compiled,done,ok⟩ := procedure_goals matched valid member
  obtain ⟨typed,scope,ρ,real⟩ := Total.initialize_path params adm init compiled
  have frame : Frame f old old := by
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · intro i x assigned
      obtain ⟨xs,rfl,_,all,_⟩ := adm
      exact all _ (List.mem_of_getElem? (show xs[i]? = some x from assigned))
    · intro i hi
      obtain ⟨xs,rfl,len,_,_⟩ := adm
      have lt : i < xs.length := by omega
      simp [initial,List.getElem?_eq_getElem lt]
  have vars := typed.actual real
  exact (block_sound done ok).2 (ρ := ρ) ⟨frame,scope,real,vars,scope.2⟩

theorem all_goals (matched : Matches ds inv) (valid : Valid inv.goals) :
    AllGoals (program ds) := by
  intro i s adm
  cases atI : ds[i]? with
  | none => simp [program,atI] at adm
  | some item =>
    cases item with
    | builtin => simp [program,atI] at adm
    | main => simp [program,atI,wp,returns]
    | proc f =>
      have lookup : (program ds).lookup i = function i f := by simp [program,atI]
      rw [lookup] at adm ⊢
      exact verified matched valid atI s adm

theorem correct (matched : Matches ds inv) (goals : Valid inv.goals) :
    Correct (program ds) :=
  sound (all_goals matched goals)

theorem released (source : CoreBytes.Projected bytes decode ds)
    (matched : Matches ds inv) (goals : Valid inv.goals) :
    ∀ q, CoreBytes.Projected bytes decode q → Correct (program q) := by
  intro q read
  cases source.unique read
  exact correct matched goals

theorem decoded (source : CoreBytes.Projected bytes decode ds)
    (matched : Matches ds inv) (goals : Valid inv.goals) :
    ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      ∀ q, CoreBytes.Projected bytes Schema.decode q →
        interpret q = some ds ∧ ds.length = q.fns.length ∧ Correct (program ds) := by
  obtain ⟨p,parsed,lowered,count⟩ := projected source
  refine ⟨p,parsed,?_⟩
  intro q read
  cases parsed.unique read
  exact ⟨lowered,count.symm,correct matched goals⟩


/-- Every admitted invocation at a decoded site executes the transfer.
The result covers all returning executions, including previously
unobserved argument values. No separate alias or return-shape premise
is needed from the validator. -/
theorem loan_return {site j : Nat} {dst : Option Nat} {args : List Actual} {s : State}
    (source : CoreBytes.Projected bytes decode ds)
    (matched : Matches ds inv) (goals : Valid inv.goals)
    (caller : ds[id]? = some (.proc f)) (siteOK : .call site dst j args ∈ f.steps)
    (ready : ∀ a ∈ args, initialized s a.value = true)
    (adm : ((program ds).lookup j).pre (actual s (argsOf args))) :
    let body := ((program ds).lookup j).body
    let input := actual s (argsOf args)
    prepare args s = some (input,paused args s) ∧
    Terminates (program ds) body input ∧
    ∀ out v h, Run (program ds) body input out (.ret v) h → h ∧
      ∃ drained, Owned.finish args dst (paused args s) out v =
        some (outgoing args dst s out v,drained) ∧
        (∀ k i, (k,i) ∈ edits args → paused args s i = none ∧ drained k = none ∧
          outgoing args dst s out v i = out k ∧ (out k).isSome = true) ∧
        (∀ i, dst ≠ some i → (∀ k, (k,i) ∉ edits args) → outgoing args dst s out v i = s i) ∧
        (∀ i, dst = some i → outgoing args dst s out v i = some v) := by
  obtain ⟨_,_,read,_⟩ := projected source
  obtain ⟨_,g,atG,_,ok⟩ := call_bound read caller siteOK
  have lookup : (program ds).lookup j = function j g := by simp [program,atG]
  have verified := correct matched goals
  refine ⟨(prepare_iff ok).mpr ⟨ready,rfl,rfl⟩,
    (verified.total j _ adm (by rw [lookup]; rfl)).1,?_⟩
  intro out v h run
  obtain ⟨checked,returned⟩ := verified.safe j _ adm _ _ _ run
  obtain ⟨_,same,postcond⟩ := returned.resolve_left (by simp)
  cases same
  rw [lookup] at postcond
  change post g (actual s (argsOf args)) out v at postcond
  have live := fun k i m => postcond.1.live k (edit_ok (i := i) ok m).1
  obtain ⟨start,drained,done,vacant⟩ := transfer ok ready live v
  have result : outgoing args dst s out v = resume args dst s out v := by
    simp [outgoing,start,done]
  rw [result]
  refine ⟨checked,drained,done,?_,fun _ off untouched => unchanged_edit off untouched,?_⟩
  · intro k i m
    exact ⟨(vacant k i m).1,(vacant k i m).2,writeback_edit ok m,live k i m⟩
  · rintro i rfl
    exact Owned.result

end Makoto.S1.Mutable
