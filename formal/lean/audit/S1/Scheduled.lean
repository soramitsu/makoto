import Addition
import Stacks

namespace Makoto.S1.Stacks

open Tasks

/- For a program with deterministic local operations there is no need
for a host adapter. Choose a possible successor. For Op.checked, this
choice must coincide with the instruction, as proved below. -/
noncomputable def localDriver (S V : Type) : Driver S V where
  issue op s := by
    classical
    exact if h : ∃ r, op.run s r then
      match h.choose with
      | .ok t => .next t
      | .error f => .fault f
    else .fault ⟨0,0,"stuck",1⟩
  cell _ _ := False
  wrap _ v _ := v
  worker _ _ := True

variable {S V : Type} {p : Program S V}

theorem local_compatible : Compatible p (localDriver S V) := by
  refine ⟨fun _ _ _ => trivial,?_⟩
  intro op s dom
  obtain ⟨t,ok⟩ := (op.valid s dom).1
  have existsStep : ∃ r, op.run s r := ⟨.ok t,ok⟩
  obtain ⟨u,e,_⟩ := (op.valid s dom).2 _ existsStep.choose_spec
  have step : op.run s (.ok u) := e ▸ existsStep.choose_spec
  simp only [localDriver,dif_pos existsStep,e]
  exact step

theorem checked_step (f : S → Except Fault S) (s t : S) (step : f s = .ok t) :
    (localDriver S V).issue (.checked f) s = .next t := by
  have ex : ∃ r, (Op.checked f).run s r := ⟨_,step⟩
  have e : ex.choose = .ok t := (show f s = ex.choose from ex.choose_spec).symm.trans step
  simp only [localDriver,dif_pos ex,e]

variable [DecidableEq V] {d : Driver S V} {q q' : Stack S V} {v : V}

def Exits (p : Program S V) (d : Driver S V) (q : Stack S V) (v : V) :=
  Reachable (machine p d) (initial 0 q) (.exit v)

theorem prefix_step {Q F : Type} {m : Machine Q V F} {a b c : State Q V F}
    (one : Step m a b) (tail : Reachable m b c) : Reachable m a c := by
  induction tail with
  | refl => exact .step .refl one
  | step _ edge ih => exact .step ih edge

theorem next_exit (step : dispatch p d q = .next q') (tail : Exits p d q' v) : Exits p d q v := by
  refine prefix_step ?_ tail
  let r : Pool (Stack S V) V := ⟨Table.empty.push (.live 0 q), Table.empty⟩
  have eq : State.running (F := Fault) (r.resume mainId 0 q') = initial 0 q' := by
    simp [r,initial,Pool.resume,Table.push,Table.empty,Table.put,mainId]
    funext j
    by_cases h : j = 1 <;> simp [h]
  rw [←eq]
  apply Step.schedule (i := mainId) (t := 0) (q := q) (r := r) rfl
  change Fire _ _ _ _ (dispatch p d q) _
  rw [step]
  exact .next

theorem finish (s : S) : Exits p d (.pop s (.ret v) .root) v :=
  .step .refl (.schedule (i := mainId) (t := 0) (q := .pop s (.ret v) .root) rfl (.exit rfl))

end Makoto.S1.Stacks

namespace Makoto.S1.Production
open Stacks

instance valueDecidableEq : DecidableEq Value := fun a b =>
  if h : a.same b = true then isTrue ((Value.same_iff _ _).mp h)
  else isFalse (fun e => h ((Value.same_iff _ _).mpr e))

theorem scheduled_execution (p : Program) (x y : Int) (fits : wf (p.eval x y)) :
    Exits (program p) (localDriver Frame Value) (start (program p) 5 (entry x y))
      (.num .u32 (p.eval x y)) := by
  let t := store (entry x y) (p.eval x y)
  let k : Kont Frame Value := .rest (returnSlot ⟨5,1⟩ 2) .root
  have op := checked_step (V := Value) (fun s => execute ⟨5,0⟩ s (binding p)) (entry x y) t
    ((instruction_eval p x y).trans (if_pos fits))
  apply next_exit (q' := .go (entry x y) (instruction ⟨5,0⟩ (binding p)) k) rfl
  apply next_exit (q' := .pop t .next k)
  · rw [instruction,dispatch,op]
    rfl
  apply next_exit (q' := .go t (returnSlot ⟨5,1⟩ 2) .root) rfl
  apply next_exit (q' := .go t (.ret fun s => (readSlot s 2).getD .unit) .root) rfl
  apply next_exit (q' := .pop t (.ret (.num .u32 (p.eval x y))) .root) rfl
  exact finish t

theorem scheduled_iff (p : Program) (h : Valid (generate p)) (x y : Int)
    (pre : Pre p x y) (v : Value) :
    Exits (program p) (localDriver Frame Value) (start (program p) 5 (entry x y)) v ↔
    v = .num .u32 (x+y) := by
  have all := (forward_iff p).mp h
  have init : ((program p).lookup 5).pre (entry x y) := ⟨x,y,rfl,pre⟩
  constructor
  · intro ran
    obtain ⟨t,post⟩ := Stacks.exit all local_compatible init ran
    change (addition p).post _ t v at post
    obtain ⟨z,rfl,_,_,eq⟩ := post
    exact congrArg (Value.num .u32) eq
  · rintro rfl
    have good := (valid_iff p).mp h
    have fit := good.1 x y pre
    have eq := good.2 x y _ pre rfl fit
    rw [← show p.eval x y = x+y from eq]
    exact scheduled_execution p x y fit

end Makoto.S1.Production
