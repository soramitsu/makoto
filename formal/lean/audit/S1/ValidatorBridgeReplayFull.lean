import ValidatorBridgeReplaySelect

/-! Check all observations, including those outside the safety model.
    The caller supplies an extra transfer only for those bodies that
    no valid selection could include. This rule has no influence on
    the closed set, on its traces or on its execution contract. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Replay
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Automatic

abbrev Extra := Schema.Program → Func → Bool → Action

def inspect (extra : Extra) (p : Schema.Program) (n : Nat) (scope : Scope) (i : Nat) :
    Option Frame := do
  if (entries p scope).contains i then examine p n scope i
  else
    let f ← p.fns[i]?
    let body ← f.body
    let (first,exits) ← Nested.review p f (extra p f false) (extra p f true) n body
    return ⟨i,first,exits⟩

def check (extra : Extra) (bs : List UInt8) (n : Nat) (claim : Array UInt8) :
    Option (Schema.Program × List Frame) := do
  let p ← Goal.Subset.readCore bs
  let scope := choose p n
  guard (!(entries p scope).isEmpty)
  let frames ← (bodies p).mapM (inspect extra p n scope)
  guard (claim == render p frames)
  return (p,frames)

def selected (p : Schema.Program) (n : Nat) (xs : List Frame) :=
  xs.filter (fun x => (kept p n).contains x.slot)

variable {extra : Extra} {p : Schema.Program} {n i : Nat} {scope : Scope}
    {ids : List Nat} {bs : List UInt8} {claim : Array UInt8} {xs : List Frame} {x : Frame}

theorem position (ok : inspect extra p n scope i = some x) :
    x.slot = i ∧
    (i ∈ entries p scope → examine p n scope i = some x) ∧
    (i ∉ entries p scope → ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
      Nested.report p f (extra p f false) (extra p f true) n code = some (x.first,x.exits)) := by
  unfold inspect at ok
  split at ok
  · rename_i here
    exact ⟨(passed ok).1,fun _ => ok,fun absent => False.elim (absent (List.contains_iff_mem.mp here))⟩
  rename_i away
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,index,code,body,v,es,run,rfl⟩ := ok
  exact ⟨rfl,fun mem => False.elim (away (List.contains_iff_mem.mpr mem)),
    fun _ => ⟨f,code,index,body,(Nested.reviewed.mp run).1⟩⟩

theorem splitFrames (ok : ids.mapM (inspect extra p n scope) = some xs) :
    xs.map Frame.slot = ids ∧
    (∀ x ∈ xs, inspect extra p n scope x.slot = some x) ∧
    (ids.filter (entries p scope).contains).mapM (examine p n scope) =
      some (xs.filter fun x => (entries p scope).contains x.slot) := by
  induction ids generalizing xs with
  | nil => cases ok; exact ⟨rfl,by simp,rfl⟩
  | cons i ids ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,run,ys,rest,rfl⟩ := ok
    obtain ⟨slots,items,partialRun⟩ := ih rest
    obtain ⟨atHead,valid,_⟩ := position run
    refine ⟨by rw [List.map_cons,slots,atHead],?_,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|inside
      · rw [atHead]; exact run
      exact items _ inside
    by_cases here : i ∈ entries p scope
    · simp [List.mapM_cons,atHead,here,valid here,partialRun]
    simp [atHead,here,partialRun]

theorem restored (ok : check extra bs n claim = some (p,xs)) :
    Goal.Subset.readCore bs = some p ∧ claim = render p xs ∧ xs.map Frame.slot = bodies p ∧
    (∀ x ∈ xs, inspect extra p n (choose p n) x.slot = some x) ∧
    replay bs n (choose p n) (kept p n == bodies p) (render p (selected p n xs)) =
      some (p,selected p n xs) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨q,read,_,shape,ys,walk,_,eq,same,rest⟩ := ok
  subst q ys
  obtain ⟨slots,items,run⟩ := splitFrames walk
  change ((bodies p).filter (kept p n).contains).mapM _ = some (selected p n xs) at run
  rw [recover (listed p n) (Maximum.distinct p)] at run
  have nonempty : kept p n ≠ [] := by
    intro zero
    change (!(kept p n).isEmpty) = true at shape
    simp [zero] at shape
  have full : (!(kept p n == bodies p) || (bodies p).all (kept p n).contains) = true := by
    by_cases h : kept p n = bodies p
    · simp [h,List.all_eq_true]
    simp [h]
  refine ⟨read,eq,slots,items,?_⟩
  have shape' := distinct p n
  unfold kept at shape' nonempty run full
  unfold kept
  simp only [replay,read,Option.bind_eq_bind,Option.bind_some,full,run]
  simp [nonempty,shape',guard]

/-- A residual frame still carries the two-walk observation theorem.
    Its exclusion applies to all scopes, flags and report bytes at
    this depth budget. It is not a counterexample to execution safety. -/
def Residual (extra : Extra) (bs : List UInt8) (p : Schema.Program) (n : Nat) (x : Frame) :=
  (∀ s w c q ys, replay bs n s w c = some (q,ys) → x.slot ∉ entries q s) ∧
    ∃ f code, p.fns[x.slot]? = some f ∧ f.body = some code ∧
      Nested.report p f (extra p f false) (extra p f true) n code = some (x.first,x.exits)

def Covered (p : Schema.Program) (n : Nat) (x : Frame) :=
  let scope := choose p n
  ∃ f code, p.fns[x.slot]? = some f ∧ f.body = some code ∧
    Interprocedural.Safe p x.slot f scope ∧
    Nested.report p f ((rule scope).action p f) (Nested.marked p f (rule scope)) n code =
      some (x.first,x.exits)

theorem source (ok : check extra bs n claim = some (p,xs)) :
    (∀ q, Represents bs q ↔ q = p) ∧ claim = render p xs ∧
    xs.map Frame.slot = bodies p ∧ (xs.map Frame.slot).Nodup ∧
    Closed p (choose p n) ∧ kept p n ≠ [] ∧
    ∀ x ∈ xs, (x.slot ∈ kept p n ∧ Covered p n x) ∨
      (x.slot ∉ kept p n ∧ Residual extra bs p n x) := by
  obtain ⟨_,eq,all,items,pass⟩ := restored ok
  obtain ⟨unique,_,same,nonempty,_,closed,_,safe⟩ := Replay.source pass
  refine ⟨unique,eq,all,by rw [all]; exact Maximum.distinct p,closed,?_,?_⟩
  · change entries p (choose p n) ≠ []
    rw [← same]
    simpa using nonempty
  intro frame mem
  by_cases here : frame.slot ∈ kept p n
  · exact .inl ⟨here,safe frame (List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr here⟩)⟩
  refine .inr ⟨here,?_,(position (items _ mem)).2.2 here⟩
  intro s w c q ys test
  have sameCore := unique q |>.mp ((Replay.source test).1 q |>.mpr rfl)
  subst q
  exact fun yes => here (covers test yes)

/-- The selection is maximal even when another caller chooses its
    own scope, reorders slots, changes the report or requests whole
    mode. Success for every body is exactly an empty residual list. -/
theorem complete (ok : check extra bs n claim = some (p,xs)) :
    kept p n = bodies p ↔
      ∃ scope c rows, replay bs n scope true c = some (p,rows) := by
  constructor
  · intro all
    have run := (restored ok).2.2.2.2
    rw [beq_iff_eq.mpr all] at run
    exact ⟨_,_,_,run⟩
  rintro ⟨scope,c,rows,pass⟩
  obtain ⟨_,_,same,_,_,_,wholeSlots,_⟩ := Replay.source pass
  have checkSlots := wholeSlots rfl
  rw [same] at checkSlots
  apply (recover (listed p n) (Maximum.distinct p)).symm.trans
  exact List.filter_eq_self.mpr fun i mem => List.contains_iff_mem.mpr (covers pass (checkSlots i mem))

#print axioms position
#print axioms splitFrames
#print axioms restored
#print axioms source
#print axioms complete
end Automatic
end Makoto.S1.ValidatorBridge.Flow.Joins.Replay
