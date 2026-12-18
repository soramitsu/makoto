import FlowFamily

/-! Lift the regenerated arithmetic obligations into a control proof.
The head is checked from an arbitrary initialized count on every round.
The caller can use only the declared relation on its by-value result. -/
namespace Makoto.S1.Bridge

variable {c : Config} {s t u old : State} {n : Int} {Q : Post State Int}

private theorem prev_input (c : Config) (x : Int) (wx : wf x) :
    clauses (initial [x]) none (prev c).requires ↔ x > c.minInput := by
  simp [clauses,prev,holds,defined,eval,compute,initial,wx]

private theorem prev_result (c : Config) (x v : Int) (wx : wf x) :
    post (prev c) (initial [x]) v ↔ wf v ∧ v = x - c.contractStep := by
  simp [post,clauses,prev,holds,defined,eval,compute,initial,wx]

private theorem drain_input (c : Config) (x : Int) (wx : wf x) :
    clauses (initial [x]) none (drain c).requires ↔ x ≤ c.maxSeed := by
  simp [clauses,drain,holds,defined,eval,compute,initial,wx]

private theorem drain_result (c : Config) (o : State) (v : Int) :
    post (drain c) o v ↔ wf v ∧ v = c.expected := by
  simp [post,clauses,drain,holds,defined,eval,compute]

theorem prev_wp (safe : c.safe) (h : Obligations c) (adm : pre (prev c) s) :
    wp (program (table c)) (5,s) (code (table c) 5 (prev c) (prev c).body)
      (returns (function (table c) 5 (prev c)) s) s := by
  obtain ⟨x,rfl,wx,req⟩ := (pre_one (f := prev c) rfl).mp adm
  have lo := (prev_input c x wx).mp req
  have bounds := h.overflow x wx lo
  change wp _ _ (code _ _ _ (.seq _ _)) _ _
  rw [wp_seq,wp_binary,thenPost,wp_ret]
  refine ⟨?_,?_,?_⟩
  · simp [binaryOK,binaryInputs,inputKind,outputKind,good,initialized,argKind,kind,
      initial,prev,fits,read,compute,wx,bounds,safe.1]
  · simp [good,initialized,argKind,kind,set,prev,fits,read,compute,initial,bounds]
  · exact (prev_result c x _ wx).mpr ⟨bounds,h.callee x wx lo bounds⟩

private def invariantOf (c : Config) : List Formula :=
  [.binary .le (.reg 1) (.num c.bound)]

private theorem next_round (saved : u 1 = some n) {v : Int} (current : t 1 = some v)
    (wv : wf v) (bounded : v ≤ c.bound) (less : v < n) :
    nextRound (invariantOf c) [.reg 1] u Q t .next := by
  rw [next_iff,invariantOf,inv_reg_le]
  refine ⟨⟨v,current,wv,bounded⟩,?_⟩
  simp only [eval,current,saved,Option.getD_some]
  have := wv.1
  omega

private theorem actual_arg (c : Config) (slot : s 1 = some n) :
    actual s [callArg c] = initial [c.arg n] := by
  cases h : c.argument <;> simp [actual,callArg,Config.arg,h,read,slot]

private theorem arg_ok (safe : c.safe) (slot : s 1 = some n) (wn : wf n) :
    callOK (drain c) s 4 [callArg c] ∧ wf (c.arg n) := by
  cases h : c.argument with
  | none =>
    simp [callOK,callArg,Config.arg,h,good,initialized,read,slot,argKind,kind,drain,fits,wn]
  | some j =>
    have bound := safe.2.2.2.2 j h
    simp [callOK,callArg,Config.arg,h,good,initialized,read,argKind,kind,drain,fits,bound]

private theorem invoke (safe : c.safe) (h : Obligations c)
    (saved : u 1 = some n) (slot : t 1 = some n) (wn : wf n) (bound : n ≤ c.bound)
    (active : n > c.stop) (taken : n > c.threshold) :
    wp (program (table c)) (6,old)
      (code (table c) 6 (drain c)
        (.seq (.call 5 4 5 [callArg c]) (.put 6 1 (.reg 4))))
      (nextRound (invariantOf c) [.reg 1] u Q) t := by
  have target : (table c)[5]? = some (.proc (prev c)) := rfl
  rw [wp_seq,wp_call target,actual_arg c slot]
  obtain ⟨goodArg,wa⟩ := arg_ok safe slot wn
  have lower : priority (table c) 5 < priority (table c) 6 := Nat.lt_succ_self 5
  refine ⟨goodArg,rfl,?_,.inl lower,?_⟩
  · exact (pre_one (f := prev c) rfl).mpr
      ⟨c.arg n,rfl,wa,(prev_input c _ wa).mpr (h.call n wn bound active taken)⟩
  · intro v returned
    obtain ⟨wv,eq⟩ := (prev_result c _ _ wa).mp returned
    obtain ⟨le,lt⟩ := h.taken n v wn bound active taken wv eq
    rw [thenPost,wp_put]
    refine ⟨?_,next_round saved (v := v) rfl wv le lt⟩
    simp [putOK,good,initialized,argKind,kind,set,drain,fits,read,wv]

private theorem iterate (safe : c.safe) (h : Obligations c)
    (saved : u 1 = some n) (slot : t 1 = some n) (wn : wf n) (bound : n ≤ c.bound)
    (active : n > c.stop) :
    wp (program (table c)) (6,old) (code (table c) 6 (drain c) (iteration c))
      (nextRound (invariantOf c) [.reg 1] u Q) t := by
  rw [iteration,wp_seq,wp_binary,thenPost,wp_branch]
  refine ⟨?_,?_,?_,?_⟩
  · simp [binaryOK,binaryInputs,inputKind,outputKind,good,initialized,argKind,kind,
      slot,drain,fits,read,compute,wn,safe.2.2.1]
    omega
  · simp [good,initialized,kind,drain,argKind,read,set,compute,slot,fits]
    omega
  · intro yes
    simp [read,set,compute,slot] at yes
    exact invoke safe h saved slot wn bound active yes
  · intro no
    simp [read,set,compute,slot] at no
    obtain ⟨le,lt⟩ := h.other n wn bound active (by omega)
    rw [wp_put]
    refine ⟨?_,next_round saved (v := c.reset) rfl safe.2.2.2.1 le lt⟩
    simp [putOK,good,initialized,argKind,kind,drain,fits,read,safe.2.2.2.1]

theorem drain_wp (safe : c.safe) (h : Obligations c) (adm : pre (drain c) s) :
    wp (program (table c)) (6,s) (code (table c) 6 (drain c) (drain c).body)
      (returns (function (table c) 6 (drain c)) s) s := by
  obtain ⟨x,rfl,wx,req⟩ := (pre_one (f := drain c) rfl).mp adm
  have upper := h.entry x wx ((drain_input c x wx).mp req)
  change wp _ _ (code _ _ _ (.seq _ (.seq (cycleStmt c) _))) _ _
  rw [wp_seq,wp_put,thenPost,wp_seq,cycleStmt,wp_loop]
  refine ⟨?_,inv_reg_le.mpr ⟨x,rfl,wx,upper⟩,?_⟩
  · simp [putOK,good,initialized,argKind,kind,drain,fits,read,initial,wx]
  intro u init
  obtain ⟨m,slot,wm,bound⟩ := inv_reg_le.mp init
  rw [wp_binary,thenPost]
  refine ⟨?_,?_,?_,?_⟩
  · simp [binaryOK,binaryInputs,inputKind,outputKind,good,initialized,argKind,kind,
      slot,drain,fits,read,compute,wm,safe.2.1]
    omega
  · simp [good,initialized,kind,drain,argKind,read,set,compute,slot,fits]
    omega
  · intro active
    simp [read,set,compute,slot] at active
    exact iterate safe h slot slot wm bound active
  · intro done
    simp [read,set,compute,slot] at done
    have eq := h.exit m wm bound (by omega)
    rw [thenPost,wp_ret]
    constructor
    · simp [good,initialized,kind,drain,argKind,read,set,slot,fits,wm]
    · apply (drain_result c (initial [x]) _).mpr
      simpa [read,set,slot] using (show wf m ∧ m = (c.expected : Int) from ⟨wm,eq⟩)

theorem obligations_wp (safe : c.safe) (h : Obligations c) : AllGoals (program (table c)) := by
  intro i st adm
  match i with
  | 5 => exact prev_wp safe h adm
  | 6 => exact drain_wp safe h adm
  | 7 => exact rfl
  | 0 | 1 | 2 | 3 | 4 | _ + 8 => exact False.elim adm

theorem obligations_forward (safe : c.safe) (h : Obligations c) :
    Forward.AllGoals (program (table c)) :=
  (Forward.exact _).mpr (obligations_wp safe h)

theorem obligations_correct (safe : c.safe) (h : Obligations c) :
    Correct (program (table c)) := Forward.sound (obligations_forward safe h)

theorem drain_total (safe : c.safe) (h : Obligations c) (x : Int)
    (wx : wf x) (le : x ≤ c.maxSeed) :
    let p := program (table c)
    Terminates p (p.lookup 6).body (initial [x]) ∧
      ∃ t g, Run p (p.lookup 6).body (initial [x]) t (.ret c.expected) g ∧ g := by
  have adm : pre (drain c) (initial [x]) :=
    (pre_one (f := drain c) rfl).mpr ⟨x,rfl,wx,(drain_input c x wx).mpr le⟩
  obtain ⟨term,t,v,g,exec,ok,out⟩ :=
    (obligations_correct safe h).total 6 (initial [x]) adm rfl
  have eq := ((drain_result c (initial [x]) v).mp out).2
  subst v
  exact ⟨term,t,g,exec,ok⟩

-- Converse at the level of generated goals. We need the arbitrary
-- pre-head obligation, not just runs reachable from the entry state.
private theorem prev_obligations (all : AllGoals (program (table c)))
    (x : Int) (wx : wf x) (lo : x > c.minInput) :
    wf (x - c.step) ∧ x - c.step = x - c.contractStep := by
  have req : pre (prev c) (initial [x]) :=
    (pre_one (f := prev c) rfl).mpr ⟨x,rfl,wx,(prev_input c x wx).mpr lo⟩
  have step := all 5 (initial [x]) req
  change wp _ _ (code (table c) 5 (prev c)
    (.seq (.binary 0 1 .sub (.reg 0) (.num c.step)) (.ret 1 (.reg 1))))
    (returns (function (table c) 5 (prev c)) (initial [x])) _ at step
  rw [wp_seq,wp_binary,thenPost,wp_ret] at step
  exact (prev_result c x (x - c.step) wx).mp step.2.2

private theorem loop_gate (all : AllGoals (program (table c)))
    (x : Int) (wx : wf x) (bound : x ≤ c.maxSeed) :
    x ≤ c.bound ∧ wp (program (table c)) (6,initial [x])
      (code (table c) 6 (drain c) (cycleStmt c))
      (thenPost (wp (program (table c)) (6,initial [x])
        (code (table c) 6 (drain c) (.ret 8 (.reg 1)))
        (returns (function (table c) 6 (drain c)) (initial [x])))
        (returns (function (table c) 6 (drain c)) (initial [x])))
      (set (initial [x]) 1 x) := by
  have req : pre (drain c) (initial [x]) :=
    (pre_one (f := drain c) rfl).mpr ⟨x,rfl,wx,(drain_input c x wx).mpr bound⟩
  have step := all 6 (initial [x]) req
  change wp _ _ (code (table c) 6 (drain c)
    (.seq (.put 0 1 (.reg 0)) (.seq (cycleStmt c) (.ret 8 (.reg 1)))))
    (returns (function (table c) 6 (drain c)) (initial [x])) _ at step
  rw [wp_seq,wp_put,thenPost,wp_seq] at step
  refine ⟨?_,step.2⟩
  rw [cycleStmt,wp_loop,inv_reg_le] at step
  obtain ⟨v,eq,_,le⟩ := step.2.1
  have same : x = v := Option.some.inj eq
  exact same ▸ le

private theorem recover_round (saved : u 1 = some n) {v : Int} (current : t 1 = some v)
    (done : nextRound (invariantOf c) [.reg 1] u Q t .next) :
    v ≤ c.bound ∧ v < n := by
  rw [next_iff,invariantOf,inv_reg_le] at done
  obtain ⟨⟨w,eq,wf,le⟩,less⟩ := done
  cases Option.some.inj (current.symm.trans eq)
  simp only [eval,current,saved,Option.getD_some] at less
  have := wf.1
  exact ⟨le,by omega⟩

private def OnCall (c : Config) (n : Int) :=
  c.arg n > c.minInput ∧
    ∀ v, wf v → v = c.arg n - c.contractStep → v ≤ c.bound ∧ v < n

private theorem recover_call (saved : u 1 = some n) (slot : t 1 = some n)
    (invokeWP : wp (program (table c)) (6,old)
      (code (table c) 6 (drain c)
        (.seq (.call 5 4 5 [callArg c]) (.put 6 1 (.reg 4))))
      (nextRound (invariantOf c) [.reg 1] u Q) t) : OnCall c n := by
  have target : (table c)[5]? = some (.proc (prev c)) := rfl
  rw [wp_seq,wp_call target,actual_arg c slot] at invokeWP
  obtain ⟨x,eq,wx,req⟩ := (pre_one (f := prev c) rfl).mp invokeWP.2.2.1
  have same : c.arg n = x := Option.some.inj (congrFun eq 0)
  subst x
  refine ⟨(prev_input c _ wx).mp req,?_⟩
  intro v wv returned
  have update := invokeWP.2.2.2.2 v ((prev_result c _ v wx).mpr ⟨wv,returned⟩)
  rw [thenPost,wp_put] at update
  exact recover_round saved rfl update.2

private theorem cases_at_head (all : AllGoals (program (table c)))
    (m : Int) (wm : wf m) (bound : m ≤ c.bound) :
    (m > c.stop → m > c.threshold → OnCall c m) ∧
    (m > c.stop → ¬ m > c.threshold → (c.reset : Int) ≤ c.bound ∧ (c.reset : Int) < m) ∧
    (¬ m > c.stop → m = c.expected) := by
  have gate := (loop_gate all 0 (by decide) (Int.natCast_nonneg _)).2
  rw [cycleStmt,wp_loop] at gate
  let frame := set (initial []) 1 m
  have slot : frame 1 = some m := rfl
  have check := gate.2 frame (inv_reg_le.mpr ⟨m,slot,wm,bound⟩)
  rw [wp_binary,thenPost] at check
  by_cases active : m > c.stop
  · have iter := check.2.2.1 (by simp [read,set,compute,frame]; omega)
    rw [iteration,wp_seq,wp_binary,thenPost,wp_branch] at iter
    refine ⟨fun _ taken => ?_,fun _ other => ?_,fun h => absurd active h⟩
    · have call := iter.2.2.1 (by simp [read,set,compute,frame]; omega)
      exact recover_call slot rfl call
    · have reset := iter.2.2.2 (by simp [read,set,compute,frame]; omega)
      rw [wp_put] at reset
      exact recover_round slot rfl reset.2
  · refine ⟨fun h => absurd h active,fun h => absurd h active,fun _ => ?_⟩
    have done := check.2.2.2 (by simp [read,set,compute,frame]; omega)
    rw [thenPost,wp_ret] at done
    exact ((drain_result c (initial [0]) m).mp done.2).2

theorem obligations_of_wp (all : AllGoals (program (table c))) : Obligations c where
  overflow x wx lo := (prev_obligations all x wx lo).1
  callee x wx lo _ := (prev_obligations all x wx lo).2
  entry x wx upper := (loop_gate all x wx upper).1
  call n wn upper active taken := ((cases_at_head all n wn upper).1 active taken).1
  taken n v wn upper active taken := ((cases_at_head all n wn upper).1 active taken).2 v
  other n wn upper := (cases_at_head all n wn upper).2.1
  exit n wn upper := (cases_at_head all n wn upper).2.2

theorem obligations_iff (safe : c.safe) :
    Obligations c ↔ Forward.AllGoals (program (table c)) :=
  ⟨obligations_forward safe,fun h => obligations_of_wp ((Forward.exact _).mp h)⟩

theorem drain_iff (safe : c.safe) (h : Obligations c) (x v : Int)
    (wx : wf x) (le : x ≤ c.maxSeed) :
    let p := program (table c)
    (∃ t g, Run p (p.lookup 6).body (initial [x]) t (.ret v) g) ↔
      v = (c.expected : Int) := by
  constructor
  · rintro ⟨t,g,exec⟩
    have adm : pre (drain c) (initial [x]) :=
      (pre_one (f := drain c) rfl).mpr ⟨x,rfl,wx,(drain_input c x wx).mpr le⟩
    obtain ⟨_,out⟩ := (obligations_correct safe h).safe 6 (initial [x]) adm _ _ _ exec
    rcases out with impossible | ⟨_,eq,result⟩
    · contradiction
    · cases eq
      exact ((drain_result c (initial [x]) v).mp result).2
  · rintro rfl
    obtain ⟨t,g,exec,_⟩ := (drain_total safe h x wx le).2
    exact ⟨t,g,exec⟩

-- Subtracting two instead of one under the same precondition faults
-- at the first instruction of prev(1), before the return can run.
theorem bad_step : ¬ Correct (program (table {step := 2})) := by
  let cfg : Config := {step := 2}
  let input := initial [1]
  have req : pre (prev cfg) input :=
    (pre_one (f := prev cfg) rfl).mpr
      ⟨1,rfl,by decide,(prev_input cfg 1 (by decide)).mpr (by unfold cfg; decide)⟩
  have exec : Run (program (table cfg)) ((program (table cfg)).lookup 5).body input input
      (.fault ⟨5,0,"overflow",1⟩) True := by
    change Run _ (.seq (code _ 5 (prev cfg) (.binary 0 1 .sub (.reg 0) (.num 2))) _) _ _ _ _
    exact .stop (overflow (by unfold cfg input; decide) (by unfold input; decide)) (by simp)
  intro ok
  have out := ok.safe 5 input req _ _ _ exec
  simp at out

end Makoto.S1.Bridge
