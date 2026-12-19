import MutCompile
import MutDecode
import FlowExtended

/-! Regeneration and total correctness of a complete table of recursive
word procedures with loans. Each return checks its contract against both
the initial and the final parameter versions. -/
namespace Makoto.S1.Mutable
open Bridge Emit Owned Windows

def compile (ds : Table) (id : Nat) (f : Fn) (entry : Scope)
    (p : Cursor) : Option Supply := do
  let r ← run ds id f entry f.body [] p
  guard (r.normal.isNone && r.breaks.isEmpty)
  return r.supply

variable {ds : Table} {id : Nat} {f : Fn} {entry : Scope} {p : Cursor} {w : Supply}
    {inv : Inventory} {bytes : CoreBytes.Bytes}

theorem block_sound (member : ds[id]? = some (.proc f))
    (done : compile ds id f entry p = some w) (ok : Proved w) :
    Proved p.supply ∧ ∀ {old s ρ}, Earlier ds id old → Context f old entry p s ρ →
      Local.Triple (program ds) (block id f) s (returns (function id f) old) := by
  simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨r,steps,_,closed,rfl⟩ := done
  simp [guard] at closed
  have body := run_sound member f.body steps
  refine ⟨body.prior ok,?_⟩
  intro old s ρ earlier h
  apply (body.execute ok (by simp [Extended.FitsStack]) earlier h).mono
  rintro t x ⟨_,_,out⟩
  cases x with
  | next => simp [Edge,closed.1] at out
  | brk => simp [Edge,closed.2] at out
  | cont => simp [Edge,Extended.Descent] at out
  | ret => exact out
  | fault | cut => cases out

-- The loop's preservation and termination obligations are generated
-- after the body but belong to the loop site. Restore stable site order.
def item (ds : Table) (id : Nat) : Option (List Goal) :=
  match ds[id]? with
  | none => none
  | some .builtin | some .main => some []
  | some (.proc f) =>
    if f.params.length = f.base.arity ∧
        (List.range f.base.arity).all (fun i => kind f.base i == some false) = true then do
      let t ← (List.range f.base.arity).foldlM (fun cur i => write cur f.base i none) ({} : Cursor)
      let reqs ← f.base.requires.mapM (expr t.path.vars none)
      let u ← compile ds id f t.path.vars (t.learn reqs)
      return (u.raised.foldr insertSite []).map Prod.snd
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
      compile ds id f t.path.vars (t.learn reqs) = some u ∧ Proved u := by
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
  refine ⟨legal.1,fun i hi => beq_iff_eq.mp (List.all_eq_true.mp legal.2 i
    (List.mem_range.mpr hi)),t,reqs,u,init,compiled,body,?_⟩
  intro goal mem
  apply ok
  simpa only [List.mem_map,order_mem] using mem

theorem verified (matched : Matches ds inv) (valid : Valid inv.goals)
    (member : ds[id]? = some (.proc f)) (old : State) (adm : pre f.base old)
    (earlier : Earlier ds id old) :
    Local.Triple (program ds) (function id f).body old (returns (function id f) old) := by
  obtain ⟨arity,params,t,reqs,u,init,compiled,done,ok⟩ := procedure_goals matched valid member
  obtain ⟨typed,scope,ρ,real⟩ := Total.initialize_path params adm init compiled
  have frame : Frame f old old := by
    refine ⟨?_,?_,fun _ _ _ => rfl,typed⟩
    · intro i x assigned
      obtain ⟨xs,rfl,_,all,_⟩ := adm
      exact all _ (List.mem_of_getElem? (show xs[i]? = some x from assigned))
    · intro i hi
      obtain ⟨xs,rfl,len,_,_⟩ := adm
      have lt : i < xs.length := by omega
      simp [initial,List.getElem?_eq_getElem lt]
  have vars := typed.actual real
  exact (block_sound member done ok).2 (ρ := ρ) earlier ⟨frame,scope,real,vars,scope.2⟩

theorem all_entries (matched : Matches ds inv) (valid : Valid inv.goals) :
    ∀ i s, ((program ds).lookup i).pre s →
      Local.Triple (program ds) ((program ds).lookup i).body s
        (returns ((program ds).lookup i) s) := by
  suffices safe : ∀ x : Nat × State, ((program ds).lookup x.1).pre x.2 →
      Local.Triple (program ds) ((program ds).lookup x.1).body x.2
        (returns ((program ds).lookup x.1) x.2) from fun i s => safe (i,s)
  intro x
  induction x using (program ds).order.wf.induction with
  | h x prior =>
    obtain ⟨i,s⟩ := x
    intro adm
    change ((program ds).lookup i).pre s at adm
    change Local.Triple (program ds) ((program ds).lookup i).body s
      (returns ((program ds).lookup i) s)
    cases atI : ds[i]? with
    | none => simp [program,atI] at adm
    | some item =>
      cases item with
      | builtin => simp [program,atI] at adm
      | main =>
        simp only [program,atI]
        exact Local.primitive (caller := (i,s)) rfl rfl
      | proc f =>
        have lookup : (program ds).lookup i = function i f := by simp [program,atI]
        rw [lookup] at adm ⊢
        exact verified matched valid atI s adm (fun j t => prior (j,t))

theorem correct (matched : Matches ds inv) (goals : Valid inv.goals) :
    Correct (program ds) :=
  Local.of_entries (all_entries matched goals)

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
