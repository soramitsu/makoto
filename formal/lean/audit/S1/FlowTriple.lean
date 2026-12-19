import FlowPath

/-! Local total-correctness rules for the decoded control fragment.
Callers need the result of the invoked callee only. In particular, the
rules make no assumption that the surrounding program is already safe. -/
namespace Makoto.S1.Bridge.Local

def Triple (p : Program State Int) (c : Code State Int) (s : State) (Q : Post State Int) : Prop :=
  Terminates p c s ∧
    ∀ t x g, Run p c s t x g → g ∧ (x = .cut ∨ Q t x)

variable {p : Program State Int} {s : State} {a b c : Code State Int} {Q R : Post State Int}
    {f g : Proc} {id site dst j d : Nat} {test : Arg} {args : List Arg}

theorem Triple.mono (h : Triple p c s Q) (lift : ∀ t x, Q t x → R t x) :
    Triple p c s R := by
  refine ⟨h.1,?_⟩
  intro t x proof exec
  obtain ⟨ok,out⟩ := h.2 t x proof exec
  exact ⟨ok,out.imp_right (lift t x)⟩

theorem Triple.mono_run (h : Triple p c s Q)
    (lift : ∀ t x, Q t x → ∀ g, Run p c s t x g → R t x) :
    Triple p c s R := by
  refine ⟨h.1,?_⟩
  intro t x proof exec
  obtain ⟨ok,out⟩ := h.2 t x proof exec
  exact ⟨ok,out.imp_right (fun post => lift t x post proof exec)⟩

theorem seq (first : Triple p a s Q) (rest : ∀ t, Q t .next → Triple p b t R)
    (stop : ∀ t x, x ≠ .next → Q t x → R t x) : Triple p (.seq a b) s R := by
  have reached : ∀ t proof, Run p a s t .next proof → Q t .next :=
    fun t proof run => (first.2 _ _ proof run).2.resolve_left (by simp)
  refine ⟨.seq first.1 (fun t proof run => (rest t (reached t proof run)).1),?_⟩
  intro t x proof exec
  cases exec with
  | cut => exact ⟨trivial,.inl rfl⟩
  | seq initial tail =>
    obtain ⟨ok,out⟩ := (rest _ (reached _ _ initial)).2 _ _ _ tail
    exact ⟨⟨(first.2 _ _ _ initial).1,ok⟩,out⟩
  | stop initial ends =>
    obtain ⟨ok,out⟩ := first.2 _ _ _ initial
    exact ⟨ok,out.imp_right (stop t x ends)⟩

theorem branch {cond : State → Bool} (yes : cond s = true → Triple p a s Q)
    (no : cond s = false → Triple p b s Q) : Triple p (.branch cond a b) s Q := by
  constructor
  · cases h : cond s with
    | true => exact .yes h (yes h).1
    | false => exact .no h (no h).1
  · intro t x proof exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | yes h arm => exact (yes h).2 _ _ _ arm
    | no h arm => exact (no h).2 _ _ _ arm

theorem guarded {cond : State → Bool} (ok : cond s = true) (body : Triple p a s Q) :
    Triple p (.branch cond a b) s Q :=
  branch (fun _ => body) (fun no => by rw [ok] at no; contradiction)

theorem choose (ok : good f s test true)
    (yes : read s test = 1 → Triple p a s Q)
    (no : read s test ≠ 1 → Triple p b s Q) :
    Triple p (Bridge.choose id site f test a b) s Q := by
  apply guarded
  · exact decide_eq_true ok
  · exact branch (fun h => yes (of_decide_eq_true h)) (fun h => no (of_decide_eq_false h))

theorem brk (h : Q s (.brk d)) : Triple p (.brk d) s Q := by
  refine ⟨.brk,?_⟩
  intro _ _ _ run
  cases run with
  | cut => exact ⟨trivial,.inl rfl⟩
  | brk => exact ⟨trivial,.inr h⟩

theorem cont (h : Q s (.cont d)) : Triple p (.cont d) s Q := by
  refine ⟨.cont,?_⟩
  intro _ _ _ run
  cases run with
  | cut => exact ⟨trivial,.inl rfl⟩
  | cont => exact ⟨trivial,.inr h⟩

-- I strengthens the invariant J written in the decoded syntax. A proof
-- may thereby retain frame and version information at an arbitrary head.
theorem loop {I J : State → Prop} {ord : Order State}
    (init : I s) (strong : ∀ u, I u → J u)
    (body : ∀ u, I u → Triple p a u (loopPost true I ord u Q)) :
    Triple p (.loop J ord a) s Q := by
  induction s using ord.wf.induction with
  | h u earlier =>
    have round := body u init
    have again : ∀ t x proof, Run p a u t x proof → back x = true →
        Triple p (.loop J ord a) t Q := by
      intro t x proof exec keep
      rcases (round.2 _ _ _ exec).2 with cut | post
      · subst x
        contradiction
      · rw [loopPost,if_pos keep] at post
        exact earlier t (post.2 rfl) post.1
    refine ⟨.loop round.1 (fun t x proof r h => (again t x proof r h).1),?_⟩
    intro t x proof exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | repeatRound step keep rest =>
      obtain ⟨ok,out⟩ := (again _ _ _ step keep).2 _ _ _ rest
      exact ⟨⟨strong _ init,(round.2 _ _ _ step).1,ok⟩,out⟩
    | leave step done =>
      obtain ⟨ok,out⟩ := round.2 _ _ _ step
      refine ⟨⟨strong _ init,ok⟩,?_⟩
      rcases out with cut | post
      · rw [cut]
        exact .inl rfl
      · rw [loopPost,done] at post
        exact .inr post

-- Decoded leaves contain checked guards, ordinary state transitions and
-- fault exits. Prove their WP rule without a global AllGoals hypothesis.
def direct : Code State Int → Bool
  | .branch _ left right => direct left && direct right
  | .seq .. | .call .. | .loop .. => false
  | _ => true

theorem primitive {caller : Nat × State} (leaf : direct c = true)
    (ok : wp p caller c Q s) : Triple p c s Q := by
  induction c with
  | seq | call | loop => contradiction
  | abort => contradiction
  | branch _ _ _ left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp leaf
    exact branch (fun h => left l (ok.1 h)) (fun h => right r (ok.2 h))
  | brk => exact brk ok
  | cont => exact cont ok
  | skip =>
    refine ⟨.skip,?_⟩
    intro _ _ _ exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | skip => exact ⟨trivial,.inr ok⟩
  | ret =>
    refine ⟨.ret,?_⟩
    intro _ _ _ exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | ret => exact ⟨trivial,.inr ok⟩
  | check =>
    refine ⟨.check,?_⟩
    intro _ _ _ exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | check => exact ⟨ok.1,.inr ok.2⟩
  | act op =>
    obtain ⟨⟨t,step⟩,sound⟩ := op.valid s ok.1
    refine ⟨.act ⟨_,step⟩,?_⟩
    intro _ _ _ exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | error run =>
      obtain ⟨_,eq,_⟩ := sound _ run
      contradiction
    | act run =>
      obtain ⟨_,eq,post⟩ := sound _ run
      cases eq
      exact ⟨trivial,.inr (ok.2 _ post)⟩

end Makoto.S1.Bridge.Local

namespace Makoto.S1.Bridge.Total

abbrev Triple (ds : Table) := Local.Triple (program ds)

variable {ds : Table} {s : State} {a b c : Code State Int} {Q R : Post State Int}
    {f g : Proc} {id site dst j d : Nat} {test : Arg} {args : List Arg}

theorem Triple.mono (h : Triple ds c s Q) (lift : ∀ t x, Q t x → R t x) :
    Triple ds c s R :=
  Local.Triple.mono h lift

theorem Triple.mono_run (h : Triple ds c s Q)
    (lift : ∀ t x, Q t x → ∀ g, Run (program ds) c s t x g → R t x) :
    Triple ds c s R :=
  Local.Triple.mono_run h lift

theorem seq (first : Triple ds a s Q) (rest : ∀ t, Q t .next → Triple ds b t R)
    (stop : ∀ t x, x ≠ .next → Q t x → R t x) : Triple ds (.seq a b) s R :=
  Local.seq first rest stop

private theorem guarded {cond : State → Bool} (ok : cond s = true) (body : Triple ds a s Q) :
    Triple ds (.branch cond a b) s Q :=
  Local.guarded ok body

theorem choose (ok : good f s test true)
    (yes : read s test = 1 → Triple ds a s Q)
    (no : read s test ≠ 1 → Triple ds b s Q) :
    Triple ds (Bridge.choose id site f test a b) s Q :=
  Local.choose ok yes no

theorem brk (h : Q s (.brk d)) : Triple ds (.brk d) s Q :=
  Local.brk h

theorem cont (h : Q s (.cont d)) : Triple ds (.cont d) s Q :=
  Local.cont h

theorem loop {I J : State → Prop} {ord : Order State}
    (init : I s) (strong : ∀ u, I u → J u)
    (body : ∀ u, I u → Triple ds a u (loopPost true I ord u Q)) :
    Triple ds (.loop J ord a) s Q :=
  Local.loop init strong body

def Simple : Stmt → Prop
  | .skip | .put .. | .binary .. | .check .. | .ret .. => True
  | _ => False

theorem simple {stmt : Stmt} {caller : Nat × State} (prim : Simple stmt)
    (wpOk : wp (program ds) caller (code ds id f stmt) Q s) :
    Triple ds (code ds id f stmt) s Q := by
  apply Local.primitive _ wpOk
  cases stmt <;> first | rfl | contradiction

-- The admission proof establishes the modular call requirement. The
-- supplied callee triple is already specialized to this admitted state.
theorem call (target : ds[j]? = some (.proc g)) (ok : callOK f s dst args)
    (arity : args.length = g.arity) (_adm : pre g (actual s args))
    (child : Triple ds (code ds j g g.body) (actual s args)
      (returns (function ds j g) (actual s args)))
    (after : ∀ v, post g (actual s args) v → Q (set s dst v) .next) :
    Triple ds (code ds id f (.call site dst j args)) s Q := by
  have callee : Triple ds ((program ds).lookup j).body (actual s args)
      (returns (function ds j g) (actual s args)) := by rw [lookup target]; exact child
  rw [code,target]
  apply guarded
  · exact decide_eq_true ⟨ok,arity⟩
  · refine ⟨.call callee.1,?_⟩
    intro _ _ _ exec
    cases exec with
    | cut => exact ⟨trivial,.inl rfl⟩
    | call run =>
      obtain ⟨held,out⟩ := callee.2 _ _ _ run
      exact ⟨held,.inr (after _ (out.resolve_left (by simp)))⟩
    | @propagate _ _ x _ _ _ _ run notReturn =>
      obtain ⟨held,out⟩ := callee.2 _ _ _ run
      refine ⟨held,.inl ?_⟩
      rcases out with rfl | result
      · rfl
      · cases x with
        | ret v => exact False.elim (notReturn v rfl)
        | _ => contradiction

end Makoto.S1.Bridge.Total
