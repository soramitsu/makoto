import LocalBranch

/-!
Keep the locations of guard evaluations relative to descriptor reads.
Splitting a C log into two lists would miss a read moved from after
a guard to before it. Follow the same tree using the computed decisions.
-/
namespace NativeProof.LocalInterleave
open LocalControl (Tree State Output Guards run eval write record)
open LocalFlags (Flags flags)

inductive Mark where
  | test (site taken : Nat)
  | sample (site : Nat)
  deriving Repr, DecidableEq

abbrev Order := List Mark

def decisions (xs : Order) : Guards :=
  xs.filterMap fun
    | .test i b => some (i,b)
    | .sample _ => none

def sites (xs : Order) : List Nat :=
  xs.filterMap fun
    | .test _ _ => none
    | .sample i => some i

def weave : Tree → Guards → Option Order
  | .blocked, _ => none
  | .finish, gs => if gs.isEmpty then some [] else none
  | .put _ _ next, gs => weave next gs
  | .sample p next, gs => (weave next gs).map (.sample p.1 :: ·)
  | .branch i _ yes no, gs =>
    match gs with
    | [] => none
    | (j,b) :: tail =>
      if j = i ∧ b ≤ 1 then
        (if b = 1 then weave yes tail else weave no tail).map (.test j b :: ·)
      else none

-- For any terminating projection, weaving cannot invent, reorder or
-- discard a decision or sample in either constituent list.
theorem faithful {x : Flags} {s : State} {t : Tree} {o : Output}
    (ok : run x s t = some o) :
    ∃ es, weave t o.guards = some es ∧ decisions es = o.guards ∧
      sites es = o.path.map Prod.fst := by
  induction t generalizing s o with
  | blocked => contradiction
  | finish =>
    simp [run, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, _, _, rfl⟩ := ok
    exact ⟨[], rfl, rfl, rfl⟩
  | put i e next ih =>
    cases h : write x s i e with
    | none => simp [run, h] at ok
    | some after =>
      simp [run, h] at ok
      exact ih ok
  | sample p next ih =>
    cases h : run x s next with
    | none => simp [run, h] at ok
    | some out =>
      simp [run, h] at ok
      subst o
      obtain ⟨es, w, d, a⟩ := ih h
      exact ⟨.sample p.1 :: es, by simp [weave, w], d, congrArg (p.1 :: ·) a⟩
  | branch i e yes no ihYes ihNo =>
    cases h : eval x s e with
    | none => simp [run, h] at ok
    | some v =>
      cases b : v.tag
      · cases r : run x s no with
        | none => simp [run, h, b, r] at ok
        | some out =>
          simp [run, h, b, r] at ok
          subst o
          obtain ⟨es, w, d, a⟩ := ihNo r
          exact ⟨.test i 0 :: es, by simp [weave, record, w], congrArg ((i,0) :: ·) d, a⟩
      · cases r : run x s yes with
        | none => simp [run, h, b, r] at ok
        | some out =>
          simp [run, h, b, r] at ok
          subst o
          obtain ⟨es, w, d, a⟩ := ihYes r
          exact ⟨.test i 1 :: es, by simp [weave, record, w], congrArg ((i,1) :: ·) d, a⟩

def schedule := LocalBranch.log.map (weave LocalBranch.tree)

theorem coverage :
    (schedule.filterMap id).length = 35 ∧
    ((schedule.filterMap id).map List.length).sum = 810 := by decide +kernel

theorem observed {rows : List Order} (matched : rows.map some = schedule)
    {n : Nat} {x : Flags} (here : flags[n]? = some x) :
    ∃ es out, rows[n]? = some es ∧ LocalBranch.execute x = some out ∧
      weave LocalBranch.tree out.guards = some es ∧ decisions es = out.guards ∧
      sites es = out.path.map Prod.fst := by
  have valid := List.all_eq_true.mp LocalFlags.inventory.1 x (List.mem_of_getElem? here)
  have ran := LocalBranch.complete x
  rw [if_pos valid] at ran
  obtain ⟨es, w, d, a⟩ := faithful ran
  have get := congrArg (fun ys => ys[n]?) matched
  change weave LocalBranch.tree (LocalBranch.guards x) = some es at w
  simp only [schedule, LocalBranch.log, List.getElem?_map, here, Option.map_some, w,
    Option.map_eq_some_iff, Option.some.injEq] at get
  obtain ⟨_, h, rfl⟩ := get
  exact ⟨_, _, h, ran, w, d, a⟩

run_cmd do
  checkNativeProofAxioms ``faithful
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``observed

end NativeProof.LocalInterleave
