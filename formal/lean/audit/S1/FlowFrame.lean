import FlowCut

/-! Soundness of the write set for the decoded fragment. A propagated
fault or cut can expose the current callee's frame. Only a resumed
execution has a final state belonging to the caller. Neither the truth
of the observations nor correctness of the callees is assumed. -/
namespace Makoto.S1.Bridge.Emit

def Resumed : Flow Int → Prop
  | .cut | .fault _ => False
  | _ => True

def Frame (f : Proc) (mark : Nat → Bool) (s t : State) :=
  (∀ i, s i ≠ t i → mark i) ∧
  (∀ i, (s i).isSome → (t i).isSome) ∧
  (Typed f s → Typed f t)

variable {f : Proc} {mark left right : Nat → Bool} {s t u : State}
    {ds : Table} {id site dst : Nat} {x : Flow Int} {obs : Prop}
    {a b : Code State Int} {test : Arg} {head body stmt : Stmt}

theorem Frame.refl : Frame f mark s s :=
  ⟨fun _ h => (h rfl).elim, fun _ h => h, fun h => h⟩

theorem Frame.trans (h : Frame f mark s t) (k : Frame f mark t u) : Frame f mark s u := by
  refine ⟨?_,fun i live => k.2.1 i (h.2.1 i live),fun typed => k.2.2 (h.2.2 typed)⟩
  intro i diff
  by_cases eq : s i = t i
  · exact k.1 i (fun e => diff (eq.trans e))
  · exact h.1 i eq

private theorem Frame.mono (h : Frame f left s t) (inc : ∀ i, left i → right i) :
    Frame f right s t :=
  ⟨fun i e => inc i (h.1 i e),h.2⟩

private theorem Frame.write {v : Int} {k : Bool}
    (slot : kind f dst = some k) (bound : fits k v) :
    Frame f (fun i => i == dst) s (set s dst v) := by
  constructor
  · intro i diff
    by_cases eq : i = dst
    · exact beq_iff_eq.mpr eq
    · exact (diff (by simp [set,eq])).elim
  constructor
  · intro i live
    by_cases eq : i = dst <;> simp [set,eq,live]
  · intro typed i w hw
    by_cases eq : i = dst
    · subst i
      simp [set] at hw
      subst w
      exact ⟨k,slot,bound⟩
    · exact typed i w (by simpa [set,eq] using hw)

private theorem resumed_back (again : back x) : Resumed x := by
  cases x <;> simp [back,Resumed] at *

private theorem resumed_escape (i : Nat) (h : Resumed (escape i x)) : False := by
  cases x <;> cases h

-- A checked return always has a word result. We establish that fact
-- independently of the frame theorem, then use it at call destinations.
private def Returns (ds : Table) :=
  ∀ {j s t v g}, Run (program ds) ((program ds).lookup j).body s t (.ret v) g → wf v

private def Checked (ds : Table) (f : Proc) (mark : Nat → Bool) (c : Code State Int) :=
  ∀ {s t x g}, Run (program ds) c s t x g → Resumed x →
    (∀ v, x = .ret v → wf v) ∧ (Returns ds → Frame f mark s t)

private theorem guarded {cond : State → Bool} {e : Fault}
    (r : Run (program ds) (.branch cond a (.abort e)) s t x obs) (live : Resumed x) :
    cond s = true ∧ Run (program ds) a s t x obs := by
  cases r with
  | cut => cases live
  | yes ok arm => exact ⟨ok,arm⟩
  | no _ arm => cases arm <;> cases live

private theorem Checked.seq (h : Checked ds f left a) (k : Checked ds f right b) :
    Checked ds f (fun i => left i || right i) (.seq a b) := by
  intro s t x g run live
  have l : ∀ i, left i → left i || right i := fun _ m => Bool.or_eq_true_iff.mpr (.inl m)
  have r : ∀ i, right i → left i || right i := fun _ m => Bool.or_eq_true_iff.mpr (.inr m)
  cases run with
  | cut => cases live
  | seq first rest =>
    exact ⟨(k rest live).1,fun ret =>
      ((h first trivial).2 ret |>.mono l).trans ((k rest live).2 ret |>.mono r)⟩
  | stop first _ => exact ⟨(h first live).1,fun ret => ((h first live).2 ret).mono l⟩

private theorem Checked.choose (h : Checked ds f left a) (k : Checked ds f right b) :
    Checked ds f (fun i => left i || right i) (choose id site f test a b) := by
  intro s t x g run live
  obtain ⟨_,r⟩ := guarded run live
  cases r with
  | cut => cases live
  | yes _ arm =>
    exact ⟨(h arm live).1,fun ret =>
      ((h arm live).2 ret).mono (fun _ m => Bool.or_eq_true_iff.mpr (.inl m))⟩
  | no _ arm =>
    exact ⟨(k arm live).1,fun ret =>
      ((k arm live).2 ret).mono (fun _ m => Bool.or_eq_true_iff.mpr (.inr m))⟩

def roundCode (ds : Table) (id : Nat) (f : Proc) (site : Nat) (head : Stmt)
    (test : Arg) (body : Stmt) : Code State Int :=
  .seq (code ds id f head) (choose id site f test (code ds id f body) (.brk 0))

private theorem checked_round
    (h : Checked ds f (fun i => writes i head) (code ds id f head))
    (k : Checked ds f (fun i => writes i body) (code ds id f body)) :
    Checked ds f (fun i => writes i head || writes i body)
      (roundCode ds id f site head test body) := by
  have br : Checked ds f (fun _ => false) (.brk 0) := by
    intro s t x g run live
    cases run
    · cases live
    · exact ⟨by simp,fun _ => .refl⟩
  intro s t x g run live
  simpa using h.seq (k.choose br) run live

private theorem Checked.loop {invariant : State → Prop} {ord : Order State}
    (h : Checked ds f mark a) : Checked ds f mark (.loop invariant ord a) := by
  intro s t x g run live
  generalize eq : Code.loop invariant ord a = c at run
  induction run with
  | cut => cases live
  | repeatRound round again _ _ ih =>
    cases eq
    obtain ⟨word,after⟩ := ih live rfl
    exact ⟨word,fun ret => ((h round (resumed_back again)).2 ret).trans (after ret)⟩
  | @leave _ _ _ y _ _ _ round _ =>
    cases eq
    have ok : Resumed y := by cases y <;> first | trivial | cases live
    refine ⟨?_,(h round ok).2⟩
    intro v hv
    apply (h round ok).1 v
    cases y <;> simp [unwind] at * <;> grind
  | _ => contradiction

private theorem checked_store {k : Bool} {value : State → Int}
    (run : Run (program ds)
      (.act (.checked fun u => .ok (set u dst (value u)))) s t x obs)
    (live : Resumed x) (slot : kind f dst = some k) (bound : fits k (value s)) :
    (∀ v, x = .ret v → wf v) ∧ (Returns ds → Frame f (fun i => i == dst) s t) := by
  cases run with
  | act write =>
    simp [Op.checked] at write
    subst t
    exact ⟨by simp,fun _ => Frame.write slot bound⟩
  | cut | error => cases live

private theorem checked_code (stmt : Stmt) :
    Checked ds f (fun i => writes i stmt) (code ds id f stmt) := by
  induction stmt with
  | skip | check | brk | cont =>
    intro s t x g run live
    rw [code] at run
    cases run <;> exact ⟨by simp,fun _ => .refl⟩
  | seq _ _ h k => exact h.seq k
  | branch _ _ _ _ h k => exact h.choose k
  | loop _ _ _ _ _ _ h k => exact Checked.loop (checked_round h k)
  | ret i a =>
    intro s t x g run live
    rw [code] at run
    obtain ⟨test,r⟩ := guarded run live
    have valid : good f s a false := of_decide_eq_true test
    cases r
    · cases live
    · exact ⟨by rintro _ h; cases h; exact valid.2.2,fun _ => .refl⟩
  | put i d a =>
    intro s t x g run live
    rw [code] at run
    obtain ⟨test,r⟩ := guarded run live
    have valid : putOK f s d a := of_decide_eq_true test
    exact checked_store r live (valid.1.trans valid.2.2.1) valid.2.2.2
  | binary i d op a b =>
    intro s t x g run live
    rw [code] at run
    obtain ⟨test,r⟩ := guarded run live
    obtain ⟨fitsValue,w⟩ := guarded r live
    have valid : binaryInputs f s d op a b := of_decide_eq_true test
    exact checked_store w live valid.1 (of_decide_eq_true fitsValue)
  | call i d j args =>
    intro s t x g run live
    rw [code] at run
    split at run
    next callee _ =>
      obtain ⟨test,r⟩ := guarded run live
      have valid : callOK f s d args ∧ args.length = callee.arity := of_decide_eq_true test
      cases r with
      | cut => cases live
      | call child => exact ⟨by simp,fun ret => Frame.write valid.1.1 (ret child)⟩
      | propagate _ _ => exact (resumed_escape _ live).elim
    next => cases run <;> cases live

theorem return_word (ds : Table) {j : Nat} {v : Int}
    (r : Run (program ds) ((program ds).lookup j).body s t (.ret v) obs) : wf v := by
  simp only [program] at r
  split at r
  · exact (checked_code _ r trivial).1 _ rfl
  · cases r; exact (by decide : wf 0)
  · cases r

theorem run_frame (r : Run (program ds) (code ds id f stmt) s t x obs)
    (live : Resumed x) : Frame f (fun i => writes i stmt) s t :=
  (checked_code _ r live).2 (return_word ds)

theorem round_frame (r : Run (program ds) (roundCode ds id f site head test body) s t x obs)
    (again : back x) : Frame f (fun i => writes i head || writes i body) s t :=
  (checked_round (checked_code _) (checked_code _) r (resumed_back again)).2 (return_word ds)

/-- A pre-head state reached after zero or more back-edges. The head
itself can stop the round with a depth-zero continue. -/
inductive Rounds (ds : Table) (id : Nat) (f : Proc) (site : Nat)
    (head : Stmt) (test : Arg) (body : Stmt) (s : State) : State → Prop where
  | start : Rounds ds id f site head test body s s
  | step {t u : State} {x : Flow Int} {g : Prop}
      (prior : Rounds ds id f site head test body s t)
      (run : Run (program ds) (roundCode ds id f site head test body) t u x g)
      (again : back x) : Rounds ds id f site head test body s u

theorem Rounds.frame (rounds : Rounds ds id f site head test body s u) :
    Frame f (fun i => writes i head || writes i body) s u := by
  induction rounds with
  | start => exact .refl
  | step _ r again ih => exact ih.trans (round_frame r again)

-- A finite observation may stop immediately before a head or within
-- its final round. Only the pre-head state is passed to cut_reached.
theorem loop_last {qs : List Formula} {rank : List Formula}
    (r : Run (program ds) (code ds id f (.loop site head test qs rank body)) s t x obs) :
    ∃ u, Rounds ds id f site head test body s u ∧
      ((x = .cut ∧ t = u) ∨
        ∃ y g, Run (program ds) (roundCode ds id f site head test body) u t y g ∧
          back y = false ∧ x = unwind y) := by
  change Run _ (.loop _ _ (roundCode ds id f site head test body)) _ _ _ _ at r
  generalize start : s = v at r
  have prior : Rounds ds id f site head test body s v := start ▸ .start
  rw [← start]
  clear start
  generalize eq : Code.loop (inv qs rank) (order rank) (roundCode ds id f site head test body) = c at r
  induction r with
  | cut => exact ⟨_,prior,.inl ⟨rfl,rfl⟩⟩
  | repeatRound round again _ _ ih =>
    cases eq
    exact ih (prior.step round again) rfl
  | leave round stop =>
    cases eq
    exact ⟨_,prior,.inr ⟨_,_,round,stop,rfl⟩⟩
  | _ => contradiction

theorem cut_reached {p q : Cursor} {ρ : Env}
    (ready : Scoped p.path) (old : Realizes p.path s ρ) (typed : Typed f s)
    (rounds : Rounds ds id f site head test body s u)
    (update : cut f p head body = some q) :
    Scoped q.path ∧ ∃ σ, Realizes q.path u σ ∧ ∀ j, j < p.path.decls.length → σ j = ρ j := by
  obtain ⟨changes,still,kept⟩ := rounds.frame
  refine cut_sound ready old (kept typed) ?_ (fun i _ => changes i) update
  intro i live
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp live
  exact Option.isSome_iff_exists.mp (still i (by simp [old.2.2 i v h]))

end Makoto.S1.Bridge.Emit
