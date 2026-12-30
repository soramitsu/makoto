import DataErasedTableGoals

/-! The ordinary call-stack safety and termination arguments, using
    regenerated proof blocks at each level of the call graph. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable [Meaning] {rule : Calls.Rule} {p : Program} {f h : Func}
    {b : Budget} {M : Nat → Nat} {Q0 : Store → Value → Prop} {n fid budget : Nat}
    {args : List Value}

def Covered (p : Program) (fuel : Nat) : Prop :=
  ∀ (i : Nat) g code, p.fns[i]? = some g → g.body = some code →
    ∃ raw : Block, ∃ gs, code = raw.map slotOf ∧ questions p g raw fuel = some gs ∧ ∀ o ∈ gs, o.Valid p

omit [Meaning] in
mutual
theorem calleeSlot (x : Stmt) : callees (slotOf x) = callees x := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> first | rfl | skip
  case Ghost k => cases k <;> rfl
  case If c left right =>
    simp only [slotOf,slotsOf_eq,callees,calleeSlots left,calleeSlots right]
  case While h c inv dec b flag =>
    simp only [slotOf,slotsOf_eq,callees,calleeSlots h,calleeSlots b]
  case Switch o as =>
    simp only [slotOf,callees,calleeArms as]
theorem calleeSlots (raw : Block) : calleesIn (raw.map slotOf) = calleesIn raw := by
  cases raw with
  | nil => rfl
  | cons x xs => simp only [List.map_cons,calleesIn,calleeSlot x,calleeSlots xs]
theorem calleeArms (as : List SwitchArm) : calleesOf (slotArms as) = calleesOf as := by
  cases as with
  | nil => rfl
  | cons a as =>
    obtain ⟨pat,body⟩ := a
    simp only [slotArms,slotsOf_eq,calleesOf,calleeSlots body,calleeArms as]
end

theorem correct (law : Lawful rule) (accepted : Calls.accepts rule p = true) (proved : Covered p budget) (n : Nat) : Goal.Correct rule p h Q0 b M n := by
  induction n using Nat.strongRecOn with
  | ind N ih =>
    intro i g code vs c S fn body top store fid good pre sane rest
    obtain ⟨raw,gs,rfl,made,valid⟩ := proved i g code fn body
    have fn' : p.fns[S.live.fid]? = some g := by rw [fid]; exact fn
    exact followsCode (nested law (Calls.checkedAll accepted) vs N ih) made
      (fun o inside _ => valid o inside) (by simp [nested]) good pre (fun _ _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial)
      (actTyped sane.1.shape fn') (by rw [store]; rfl) c top (Nat.le_refl _) S rfl fn' sane (by rw [store]; exact loadedSized) rest

/-- Safety with calls. A call returns a value that satisfies the
    postconditions of its function, or runs out of its depth, its steps or its
    evaluation fuel. -/
theorem safeCalls {code : Block} (law : Lawful rule) (accepted : Calls.accepts rule p = true) (proved : Covered p budget) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    Ends (Promises p f args) (Calls.enter p fid args b n input) := by
  rcases Nat.eq_zero_or_pos b.depth with zero | depth
  · simp [Calls.enter,zero,Ends]
  · have fine := Calls.checkedAll accepted fid f index (by simp [body])
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq; cases eq
    rw [Calls.starts begins]
    exact correct law accepted proved n fid f code args _ _ index body rfl rfl rfl (suits good) pre
      ⟨Calls.entered fine begins input,Calls.bootSynced begins.1 begins.2.2.1⟩ fun _ _ _ _ h => h.2

theorem terminates {level : Nat → Nat} (law : Lawful rule) (accepted : Calls.accepts rule p = true) (settled : Covered p budget)
    (layered : Layered p level) : ∀ (m i : Nat) g, level i = m → p.fns[i]? = some g → g.mayDiverge = false →
      ∀ vs, Goal.Returns rule p h Q0 M i g vs := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m outer =>
    intro i g at' fn finite
    have all : ∀ ys, Acc Less ys → ∀ vs, size p g (inputs vs) = ys → Goal.Returns rule p h Q0 M i g vs := by
      intro ys acc
      induction acc with
      | intro ys _ inner =>
        intro vs eq code c live saved body top store fid good pre whole rest
        obtain ⟨raw,gs,rfl,made,valid⟩ := settled i g code fn body
        have fn' : p.fns[live.fid]? = some g := by rw [fid]; exact fn
        have known : ∀ j g' us, p.fns[j]? = some g' → (j = i ∨ level j < level i) → g'.mayDiverge = false →
            (g' = g → Less (size p g (inputs us)) (size p g (inputs vs))) → Goal.Returns rule p h Q0 M j g' us := by
          intro j g' us fnj within finite' low
          rcases within with rfl | lower
          · rw [fn] at fnj; cases fnj
            exact inner _ (eq ▸ low rfl) us rfl
          · exact outer (level j) (at' ▸ lower) j g' rfl fnj finite' us
        exact followsCode (n := 0) (ending law (Calls.checkedAll accepted) vs (fun j => j = i ∨ level j < level i)
            (fun us => Less (size p g (inputs us)) (size p g (inputs vs))) known) made (fun o inside _ => valid o inside)
          (fun _ => finite) good pre (fun _ _ h => h) (fun _ h => h) (by simpa only [calleeSlots] using layered i g _ fn body finite)
          (actTyped (S := ⟨live,Calls.noInput,saved,0⟩) whole.1.shape fn') (by rw [store]; rfl) c top live saved rfl fn' whole (by rw [store]; exact loadedSized) rest
    exact fun vs => all _ (ends' _ _ rfl) vs rfl

/-- Termination with calls. If every obligation of every function is valid,
    there is a depth and a number of steps from which each run returns a value
    that satisfies the postconditions. -/
theorem totalStack {level : Nat → Nat} {code : Block} (law : Lawful rule) (accepted : Calls.accepts rule p = true) (settled : Covered p budget)
    (layered : Layered p level) (index : p.fns[fid]? = some f) (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.enter p fid args b fuel input = .success out ∧ Promises p f args out.memory.live.store out.value := by
  have fine := Calls.checkedAll accepted fid f index (by simp [body])
  have begins : ∀ b : Budget, 0 < b.depth → Calls.Begins p fid args b f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) := by
    intro b depth
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq; cases eq
    exact begins
  have first := begins ⟨1,1⟩ (by simp)
  obtain ⟨D,T,ready⟩ := terminates (h := f) (Q0 := Promises p f args) law accepted settled layered (level fid) fid f rfl index finite args code
    ⟨Raw.start machine fid code,[],0⟩ (Calls.boot f fid (loaded f args) ⟨1,1⟩).live [] body rfl rfl rfl (suits good) pre
    ⟨⟨(Calls.entered fine first).both⟩,rfl,rfl,by simp⟩ (fun _ _ _ _ h => h.2) input
  refine ⟨D+1,T,fun b deep long fuel enough => ?_⟩
  rw [Calls.starts (begins b (by omega))]
  exact ready b (b.depth-1) (by omega) (by simpa using long) (by simp only [List.length_nil]; omega) fuel enough


#print axioms calleeArms
#print axioms calleeSlots
#print axioms correct
#print axioms safeCalls
#print axioms terminates
#print axioms totalStack
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
