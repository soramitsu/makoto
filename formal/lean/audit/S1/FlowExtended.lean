import FlowCompile

/-! Exact obligation reproduction and total correctness for the extended
word fragment. The call order combines the priority of each procedure
with its measure at entry. -/
namespace Makoto.S1.Bridge.Extended
open Emit Total Windows

variable {ds : Table} {id : Nat} {f : Proc} {inv : Inventory} {bytes : CoreBytes.Bytes}

-- The priority computation is only a candidate ordering. Successful
-- decoding excludes cycles of distinct procedures by checking each edge.
def Calls (ds : Table) (caller target : Nat) :=
  caller ≠ target ∧ ∃ g argc, ds[caller]? = some (.proc g) ∧ (target,argc) ∈ callSites g.body

theorem call_chain {p : Schema.Program} {i j : Nat} (read : interpret p = some ds)
    (chain : Relation.TransGen (Calls ds) i j) : priority ds j < priority ds i := by
  have edge {x y : Nat} (call : Calls ds x y) : priority ds y < priority ds x := by
    obtain ⟨ne,g,argc,atX,mem⟩ := call
    exact (call_bound read atX mem).1.resolve_right (fun eq => ne eq.1.symm)
  induction chain with
  | single call => exact edge call
  | tail _ call prev => exact Nat.lt_trans (edge call) prev

theorem acyclic {p : Schema.Program} (read : interpret p = some ds) (i : Nat) :
    ¬ Relation.TransGen (Calls ds) i i :=
  fun cycle => Nat.lt_irrefl _ (call_chain read cycle)

private def allowedAt (ds : Table) (id : Nat) : Bool :=
  match ds[id]? with
  | some (.proc f) =>
    decide (f.arity ≤ f.locals.length) &&
    (List.range f.arity).all (fun i => kind f i == some false) &&
    f.ensures.all (readsArgs f.arity)
  | some .entry | some .external => true
  | none => false

/-- Command checks are part of compilation. Check the procedure interface
even if the body turns out to be unreachable from the program entry. -/
def allowed (ds : Table) : Bool := (List.range ds.length).all (allowedAt ds)

theorem allowed_proc (h : allowed ds = true) (member : ds[id]? = some (.proc f)) :
    (∀ i, i < f.arity → kind f i = some false) ∧ Snapshot f := by
  have lt := (List.getElem?_eq_some_iff.mp member).choose
  have here := List.all_eq_true.mp h id (List.mem_range.mpr lt)
  simp only [allowedAt,member,Bool.and_eq_true] at here
  obtain ⟨⟨_,params⟩,postOK⟩ := here
  exact ⟨fun i hi => beq_iff_eq.mp (List.all_eq_true.mp params i (List.mem_range.mpr hi)),
    snapshot postOK⟩

/-- At procedure exit all paths must return. A break cannot escape its
target loop and fallthrough is disallowed. -/
def item (ds : Table) (id : Nat) : Option (List Goal) :=
  match ds[id]? with
  | none => none
  | some .external | some .entry => some []
  | some (.proc f) => do
    let s ← (List.range f.arity).foldlM (init := ({} : Cursor)) fun t i => write t f i none
    let reqs ← f.requires.mapM (expr s.path.vars none)
    let ⟨none,[],u⟩ ← compile ds id f f.body [] (s.learn reqs) | none
    return (u.raised.foldr insertSite []).map Prod.snd

def generate (ds : Table) : Option (List Goal) := do
  return (← (List.range ds.length).mapM (item ds)).flatten

structure Matches (ds : Table) (inv : Inventory) : Prop where
  raw : generate ds = some inv.goals
  printed : inv.wellFormed = true

theorem Matches.unique {other : Inventory} (a : Matches ds inv) (b : Matches ds other) :
    inv = other := by
  have eq := Option.some.inj (a.raw.symm.trans b.raw)
  have left := a.printed
  have right := b.printed
  simp only [Inventory.wellFormed,Inventory.scoped,Bool.and_eq_true,beq_iff_eq] at left right
  cases inv
  cases other
  simp only [Inventory.mk.injEq]
  exact ⟨left.1.1.1.trans right.1.1.1.symm,eq,
    left.2.trans ((congrArg (List.map Goal.lines) eq).trans right.2.symm)⟩

private theorem selected {xs : List Nat} {parts : List (List Goal)}
    (out : xs.mapM (item ds) = some parts) (m : id ∈ xs)
    (all : Valid parts.flatten) : ∃ gs, item ds id = some gs ∧ Valid gs := by
  induction xs generalizing parts with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at out
    obtain ⟨gs,first,rest,more,rfl⟩ := out
    rw [List.flatten_cons] at all
    rcases List.mem_cons.mp m with eq | mem
    · subst x
      exact ⟨_,first,fun _ h => all _ (List.mem_append_left _ h)⟩
    · exact ih more mem (fun _ h => all _ (List.mem_append_right _ h))

theorem procedure_goals {gs : List Goal}
    (seen : generate ds = some gs) (valid : Valid gs) (member : ds[id]? = some (.proc f)) :
    ∃ t reqs w,
      (List.range f.arity).foldlM (fun s i => write s f i none) {} = some t ∧
      f.requires.mapM (expr t.path.vars none) = some reqs ∧
      compile ds id f f.body [] (t.learn reqs) = some ⟨none,[],w⟩ ∧ Proved w := by
  simp only [generate,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
    Option.some.injEq] at seen
  obtain ⟨parts,read,rfl⟩ := seen
  have mem := List.mem_range.mpr (List.getElem?_eq_some_iff.mp member).choose
  obtain ⟨rows,done,ok⟩ := selected read mem valid
  simp only [item,member,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at done
  obtain ⟨t,init,reqs,compiled,⟨out,bs,w⟩,executed,stored⟩ := done
  cases out with
  | some _ => contradiction
  | none =>
    cases bs with
    | cons => contradiction
    | nil =>
      cases stored
      refine ⟨t,reqs,w,init,compiled,executed,?_⟩
      intro g m
      apply ok
      simpa only [List.mem_map,order_mem] using m

theorem verified (strict : allowed ds = true) (matched : Matches ds inv)
    (goals : Valid inv.goals) (member : ds[id]? = some (.proc f)) :
    Verified ds id f := by
  -- Reuse the well-founded call order of the interpreted program.
  suffices all : ∀ x : Nat × State, ∀ g, ds[x.1]? = some (.proc g) → pre g x.2 →
      Triple ds (code ds x.1 g g.body) x.2 (returns (function ds x.1 g) x.2) from
    fun s adm => all (id,s) f member adm
  intro x
  induction x using (below_wf ds).induction with
  | h x earlier =>
    obtain ⟨i,s⟩ := x
    intro g atI adm
    obtain ⟨params,snap⟩ := allowed_proc strict atI
    have prior : Earlier ds i :=
      fun j callee lt atJ t => earlier (j,t) (.inl lt) callee atJ
    have smaller : Smaller ds i g s :=
      fun t accepted lt => earlier (i,t) ((self_below atI).mpr lt) g atI accepted
    obtain ⟨t,reqs,w,init,compiled,done,valid⟩ := procedure_goals matched.raw goals atI
    have cert := compile_sound atI snap prior g.body done
    obtain ⟨typed,scope,ρ,real⟩ := initialize_path params adm init compiled
    have same : Same g s s := fun _ _ => rfl
    apply (cert.execute valid scope (by simp [FitsStack]) typed same real smaller).mono
    intro y flow out
    cases flow with
    | ret => exact out
    | _ => simp [Outcome,Descent] at out

theorem correct (strict : allowed ds = true) (matched : Matches ds inv)
    (goals : Valid inv.goals) : Correct (program ds) :=
  of_verified (verified strict matched goals)

theorem released (source : CoreBytes.Projected bytes decodeFlow ds)
    (strict : allowed ds = true) (matched : Matches ds inv) (goals : Valid inv.goals) :
    ∀ q, CoreBytes.Projected bytes decodeFlow q → Correct (program q) := by
  intro q read
  cases source.unique read
  exact correct strict matched goals

theorem decoded (source : CoreBytes.Projected bytes decodeFlow ds)
    (strict : allowed ds = true) (matched : Matches ds inv) (goals : Valid inv.goals) :
    ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      ∀ q, CoreBytes.Projected bytes Schema.decode q →
        interpret q = some ds ∧ ds.length = q.fns.length ∧ Correct (program ds) := by
  obtain ⟨p,parsed,lowered,count⟩ := projected source
  refine ⟨p,parsed,?_⟩
  intro q read
  cases parsed.unique read
  exact ⟨lowered,count.symm,correct strict matched goals⟩

end Makoto.S1.Bridge.Extended
