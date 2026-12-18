import FlowBranches
import FlowRounds

/-! Compose the rules for all statements in a decoded procedure. The
static checks happen at each statement, including on untaken paths. -/
namespace Makoto.S1.Bridge.Extended
open Emit Total

private def checked (ok : Bool) (e : Engine) : Engine :=
  if ok then e else fun _ _ => none

private def ordinary (ds : Table) (id : Nat) (f : Proc) (cmd : Stmt) : Engine :=
  checked (staticOK ds id f cmd) fun _ p => do
    let (normal,w) ← run ds f cmd p
    return ⟨normal,[],w⟩

private def recur (f : Proc) (site dst : Nat) (args : List Arg) : Engine :=
  checked (decide (f.arity ≤ dst) && args.all (wordOK f)) fun _ p => do
    let q ← selfCall f p site dst args
    return ⟨some q.path,[],q.supply⟩

-- The decoder rejects unreachable suffixes. Only the normal edge feeds
-- the second statement, whose breaks follow all those of the first.
private def sequence (a b : Engine) : Engine := fun k p => do
  let l ← a k p
  let q ← l.normal
  let r ← b k ⟨q,l.supply⟩
  return {r with breaks := l.breaks ++ r.breaks}

def compile (ds : Table) (id : Nat) (f : Proc) : Stmt → Engine
  | .seq a b => sequence (compile ds id f a) (compile ds id f b)
  | .call i d j args =>
    if j = id then recur f i d args else ordinary ds id f (.call i d j args)
  | .branch _ v a b => checked (argKind f v == some true)
      (branch f v (compile ds id f a) (compile ds id f b))
  | .loop i h v qs rank b => checked (argKind f v == some true && !rank.isEmpty)
      (iteration f i h v qs rank b (compile ds id f h) (compile ds id f b))
  | .brk _ d => stopAt d
  | .cont i d => resumeAt f i d
  | cmd => ordinary ds id f cmd

variable {ds : Table} {id site dst : Nat} {f : Proc}

private theorem checked_sound {ok : Bool} {cmd : Stmt} {e : Engine}
    (valid : ok = true → Sound ds id f cmd e) : Sound ds id f cmd (checked ok e) := by
  cases ok
  · intro k p r done
    contradiction
  · exact valid rfl

private theorem ordinary_sound (snap : Snapshot f) (prior : Earlier ds id) (cmd : Stmt) :
    Sound ds id f cmd (ordinary ds id f cmd) := by
  apply checked_sound
  intro ok k p out done
  obtain ⟨⟨normal,w⟩,compiled,h⟩ := Option.bind_eq_some_iff.mp done
  cases Option.some.inj h
  refine ⟨run_prior compiled,?_,?_⟩
  · intro sc
    constructor
    · intro q eq
      change normal = some q at eq
      subst normal
      exact run_scoped compiled sc
    · intro _ _ m
      contradiction
  · intro s old ρ valid sc _ typed same real _
    have legal := (static_spec ds id f cmd).mp ok
    exact (models legal snap prior compiled valid sc typed same real).mono
      (fun _ _ h => lift_output h)

private theorem recur_sound {args : List Arg} (member : ds[id]? = some (.proc f)) :
    Sound ds id f (.call site dst id args) (recur f site dst args) := by
  apply checked_sound
  intro ok k p out done
  obtain ⟨dest,all⟩ := Bool.and_eq_true_iff.mp ok
  have words : ∀ a ∈ args, WordArg f a := by
    intro a m
    have h := List.all_eq_true.mp all a m
    cases a <;> simp [wordOK,WordArg] at h ⊢ <;> exact h
  obtain ⟨q,compiled,h⟩ := Option.bind_eq_some_iff.mp done
  cases Option.some.inj h
  refine ⟨self_prior compiled,?_,?_⟩
  · intro sc
    constructor
    · intro z eq
      cases Option.some.inj eq
      exact self_scoped compiled sc
    · intro _ _ m
      contradiction
  · intro s old ρ valid sc _ typed same real ih
    exact (self_triple member (of_decide_eq_true dest) words compiled valid sc typed same real ih).mono
      (fun _ _ h => lift_output h)

private theorem sequence_sound {a b : Stmt} {ea eb : Engine}
    (first : Sound ds id f a ea) (rest : Sound ds id f b eb) :
    Sound ds id f (.seq a b) (sequence ea eb) := by
  intro k p out done
  simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨l,left,q,atQ,r,right,rfl⟩ := done
  have fst := first left
  have snd := rest right
  refine ⟨fun ok => fst.prior (snd.prior ok),?_,?_⟩
  · intro sc
    have ready := fst.ready sc
    obtain ⟨pre,sq⟩ := ready.1 _ atQ
    have tail := snd.ready sq
    have trans {z} (h : Reach q z) : Reach p.path z := ⟨pre.trans h.1,h.2⟩
    constructor
    · exact fun z h => trans (tail.1 z h)
    · intro d z m
      exact (List.mem_append.mp m).elim (ready.2 d z) (fun mem => trans (tail.2 d z mem))
  · intro s old ρ valid sc fits typed same real ih
    obtain ⟨pre,sq⟩ := (fst.ready sc).1 _ atQ
    have stack : FitsStack k q := fun _ m y h => (fits _ m y h).mono pre.length_le
    rw [code]
    apply Total.seq (fst.execute (snd.prior valid) sc fits typed same real ih)
    · intro t next
      obtain ⟨ty,frame,z,σ,here,reached,ext⟩ := next
      cases Option.some.inj (here.symm.trans atQ)
      apply (snd.execute valid sq stack ty frame reached ih).mono
      intro u x path
      by_cases nx : x = .next
      · subst x
        obtain ⟨live,saved,y,τ,atY,reach,keep⟩ := path
        exact ⟨live,saved,y,τ,atY,reach,fun i hi => (ext i hi).trans
          (keep i (Nat.lt_of_lt_of_le hi pre.length_le))⟩
      · exact forward nx fits pre.length_le ext (fun _ m => List.mem_append_right _ m) path
    · intro t x nx h
      exact forward nx fits (Nat.le_refl _) (fun _ _ => rfl) (fun _ m => List.mem_append_left _ m) h

theorem compile_sound (member : ds[id]? = some (.proc f))
    (snap : Snapshot f) (prior : Earlier ds id) (cmd : Stmt) :
    Sound ds id f cmd (compile ds id f cmd) := by
  induction cmd with
  | skip | put | binary | check | ret => exact ordinary_sound snap prior _
  | call i d j args =>
    rw [compile]
    split
    · subst j
      exact recur_sound member
    · exact ordinary_sound snap prior _
  | seq _ _ a b => exact sequence_sound a b
  | branch _ _ _ _ a b =>
    apply checked_sound
    exact fun legal => branch_sound (beq_iff_eq.mp legal) a b
  | loop _ _ _ _ _ _ h b =>
    apply checked_sound
    exact fun legal => iteration_sound (beq_iff_eq.mp (Bool.and_eq_true_iff.mp legal).1) h b
  | brk => exact stop_sound
  | cont => exact resume_sound

namespace CompileControls

private def step : Proc :=
  ⟨"step",[⟨.source "n" 0,false⟩,⟨.temp 0,false⟩],1,[],[],
    .branch 0 (.flag false) (.ret 1 (.num 5)) (.ret 2 (.num 4)),some [.reg 0]⟩

private def runStep (cmd : Stmt) :=
  compile [.proc step] 0 step cmd []
    {path := {vars := fun i => if i = 0 then some (.var 0) else none, decls := [("n",.int)]}}

-- Both arms return, so no path reaches a subsequent statement.
theorem both_return :
    runStep step.body = some ⟨none,[],{}⟩ ∧ runStep (.seq step.body .skip) = none :=
  ⟨rfl,rfl⟩

-- If the head returns or jumps out, the loop emits neither a condition
-- nor a fallthrough edge. In particular, the dead assertion is absent.
private def abrupt (head : Stmt) : Stmt :=
  .loop 1 head (.flag true) [] [.reg 0] (.check 3 (.binary .eq (.num 0) (.num 1)))

theorem stopped_head :
    runStep (abrupt (.ret 2 (.num 0))) = some ⟨none,[],{}⟩ ∧
    runStep (.seq (abrupt (.ret 2 (.num 0))) .skip) = none ∧
    ∃ r, runStep (.loop 0 .skip (.flag true) [] [.reg 0] (abrupt (.cont 2 1))) = some r ∧
      r.supply.raised.map (fun e => e.2.id) = ["step#s2.termination.1"] ∧ ¬ Proved r.supply := by
  refine ⟨rfl,rfl,_,rfl,rfl,?_⟩
  change ¬ Valid [⟨"step#s2.termination.1","termination",[("n",.int)],
    [.eq (.bool true) (.bool true)],.and (.le (.int 0) (.var 0)) (.lt (.var 0) (.var 0))⟩]
  intro ok
  have bad : (0 : Int) = 1 :=
    ok _ List.mem_cons_self (fun _ => 1) trivial (by simp [Holds,Term.holds,Term.val])
  contradiction

-- Type checks include untaken arms. A self call cannot overwrite an
-- entry argument or use a Boolean in place of the decreasing word.
theorem reject_bad_calls :
    runStep (.call 0 0 0 [.num 0]) = none ∧
    runStep (.branch 0 (.flag false) (.call 1 1 0 [.flag true]) .skip) = none ∧
    runStep (.call 0 1 1 [.num 0]) = none :=
  ⟨rfl,rfl,rfl⟩

theorem reject_bad_flow :
    runStep (.branch 0 (.reg 0) .skip .skip) = none ∧
    runStep (.brk 0 0) = none ∧ runStep (.cont 0 0) = none :=
  ⟨rfl,rfl,rfl⟩

end CompileControls
end Makoto.S1.Bridge.Extended
