import Refinement

/- Contract declarations, chapter 04 §2.9. A clause's wd predicate bundles
   the conditions for evaluating that clause, including its refinements.
   The internal expression rules and the translation to terms are separate. -/
namespace Makoto.S1.Defined

open Refinement
variable {X S V : Type}

structure Clause (X : Type) where
  wd : X → Prop
  value : X → Prop

/-- The next clause is reached only when all earlier clauses held. Even
a clause whose value is false must be defined when it is reached. -/
def Ready (x : X) : List (Clause X) → Prop
  | [] => True
  | c :: cs => c.wd x ∧ (c.value x → Ready x cs)

def Holds (x : X) (cs : List (Clause X)) := ∀ c ∈ cs, c.value x

def emit (guard : X → Prop) : List (Clause X) → List Prop
  | [] => []
  | c :: cs =>
    (∀ x, guard x → c.wd x) :: emit (fun x => guard x ∧ c.value x) cs

def Valid (goals : List Prop) : Prop := ∀ goal ∈ goals, goal

theorem emit_iff (guard : X → Prop) (cs : List (Clause X)) :
    Valid (emit guard cs) ↔ ∀ x, guard x → Ready x cs := by
  induction cs generalizing guard with
  | nil => simp [Valid,emit,Ready]
  | cons c cs ih =>
    rw [emit]
    have cons : ∀ g gs, Valid (g :: gs) ↔ g ∧ Valid gs := by
      simp only [Valid,List.forall_mem_cons,forall_const]
    rw [cons,ih]
    exact ⟨fun ⟨wd,tail⟩ x h => ⟨wd x h, fun v => tail x ⟨h,v⟩⟩,
           fun ready => ⟨fun x h => (ready x h).1,fun x h => (ready x h.1).2 h.2⟩⟩

/-- The arbitrary list split preserves repeated occurrences of a clause. -/
theorem prefix_wd {x : X} {prior rest : List (Clause X)} {c : Clause X}
    (ready : Ready x (prior ++ c :: rest)) (earlier : Holds x prior) : c.wd x := by
  induction prior with
  | nil => exact ready.1
  | cons head tail ih =>
    exact ih (ready.2 (earlier head (by simp))) (fun a h => earlier a (by simp [h]))

theorem satisfied {x : X} {cs : List (Clause X)}
    (ready : Ready x cs) (holds : Holds x cs) : ∀ c ∈ cs, c.wd x := by
  intro c member
  obtain ⟨prior,rest,eq⟩ := List.append_of_mem member
  subst cs
  exact prefix_wd ready fun d h => holds d (by simp [h])

-- The tuple order is entry parameters, result, final mutable referents.
structure Declaration (S V : Type) where
  inputs : List (Clause S)
  outputs : List (Clause (S × V × S))
  measures : List (S → Prop)

def Declaration.contract (d : Declaration S V) : Contract S V :=
  ⟨d.inputs.map Clause.value, d.outputs.map fun c s t v => c.value (s,v,t)⟩

def generate (g : Guards S V) (d : Declaration S V) : List Prop :=
  let pre := d.contract.pre g
  let outcome := fun (s,v,t) => pre s ∧ g.outcome s t v
  emit g.entry d.inputs ++ emit outcome d.outputs ++
    d.measures.map fun wd => ∀ s, pre s → wd s

def Safe (g : Guards S V) (d : Declaration S V) : Prop :=
  (∀ s, g.entry s → Ready s d.inputs) ∧
  (∀ s t v, d.contract.pre g s → g.outcome s t v → Ready (s,v,t) d.outputs) ∧
  (∀ s, d.contract.pre g s → ∀ wd ∈ d.measures, wd s)

private theorem valid_append (xs ys : List Prop) : Valid (xs ++ ys) ↔ Valid xs ∧ Valid ys := by
  simp [Valid, or_imp, forall_and]

theorem valid_iff (g : Guards S V) (d : Declaration S V) :
    Valid (generate g d) ↔ Safe g d := by
  rw [generate, valid_append, valid_append, emit_iff, emit_iff]
  constructor
  · rintro ⟨⟨input,output⟩,measure⟩
    exact ⟨input, fun s t v pre wf => output (s,v,t) ⟨pre,wf⟩,
      fun s pre wd mem => measure _ (List.mem_map_of_mem mem) s pre⟩
  · rintro ⟨input,output,measure⟩
    refine ⟨⟨input,?_⟩,?_⟩
    · rintro ⟨s,v,t⟩ ⟨pre,wf⟩
      exact output s t v pre wf
    · intro goal mem
      obtain ⟨wd,h,rfl⟩ := List.mem_map.mp mem
      exact fun s pre => measure s pre wd h

theorem on_return {p : Program S V} {id : Nat} {s t : S} {v : V} {checks : Prop}
    {g : Guards S V} {d : Declaration S V}
    (decl : Valid (generate g d)) (ok : Correct p)
    (input : ∀ a, (p.lookup id).pre a → d.contract.pre g a)
    (output : ∀ a b w, (p.lookup id).post a b w → d.contract.post g a b w)
    (pre : (p.lookup id).pre s)
    (ran : Run p (p.lookup id).body s t (.ret v) checks) :
    checks ∧ (∀ c ∈ d.inputs, c.wd s) ∧ (∀ c ∈ d.outputs, c.wd (s,v,t)) ∧
    (∀ wd ∈ d.measures, wd s) := by
  obtain ⟨checked,flow⟩ := ok.safe id s pre t _ checks ran
  rcases flow with cut | ⟨w,eq,post⟩
  · contradiction
  cases eq
  have domain := input s pre
  have ensured := output _ _ _ post
  obtain ⟨before,after,measure⟩ := (valid_iff g d).mp decl
  refine ⟨checked,satisfied (before s domain.1) ?_,
    satisfied (after s t v domain ensured.1) ?_,measure s domain⟩
  · exact fun c h => domain.2 _ (List.mem_map_of_mem h)
  · exact fun c h => ensured.2 _ (List.mem_map_of_mem h)

private def invalid (X : Type) : Clause X := ⟨fun _ => False,fun _ => False⟩
private def stop (X : Type) : Clause X := ⟨fun _ => True,fun _ => False⟩

/-- A self-guarded check would accept the undefined first clause. -/
theorem false_self :
    (∀ x, (invalid Nat).value x → (invalid Nat).wd x) ∧
    ¬ Valid (emit (fun _ => True) [invalid Nat]) := by
  simp [emit_iff,Ready,invalid]

/-- A defined false premise protects only the later clauses. -/
theorem false_premise :
    Valid (emit (fun _ => True) [stop Nat, invalid Nat]) ∧
    ¬ Valid (emit (fun _ => True) [invalid Nat, stop Nat]) := by
  simp [emit_iff,Ready,invalid,stop]

-- A mutable slice is modelled by its length and a mutable word.
private abbrev State := Nat × Nat
private def bounds : Guards State Nat :=
  ⟨fun s => s.2 ≤ 10, fun v => v ≤ 10, fun t => t.2 ≤ 10, fun s => [s.1]⟩

/-- Even a false postcondition cannot suppress the measure check. -/
theorem measure_rejected :
    ¬ Valid (generate bounds ⟨[],[stop _],[fun _ => False]⟩) := by
  intro h
  exact ((valid_iff _ _).mp h).2.2 (0,0)
    (by simp [Contract.pre,Declaration.contract,bounds]) _ (List.mem_singleton_self _)

theorem arbitrary_final :
    ¬ Valid (generate bounds ⟨[],[⟨fun (s,_,t) => s.2 = t.2, fun _ => True⟩],[]⟩) := by
  intro h
  have bad : (0 : Nat) = 1 := (((valid_iff _ _).mp h).2.1 (1,0) (1,1) 0
    (by simp [Contract.pre,Declaration.contract,bounds])
    (by simp [Guards.outcome,bounds])).1
  contradiction

theorem arbitrary_result :
    ¬ Valid (generate bounds ⟨[],[⟨fun (_,v,_) => v = 0, fun _ => False⟩],[]⟩) := by
  intro h
  have bad : (1 : Nat) = 0 := (((valid_iff _ _).mp h).2.1 (1,0) (1,0) 1
    (by simp [Contract.pre,Declaration.contract,bounds])
    (by simp [Guards.outcome,bounds])).1
  contradiction

-- Earlier input and output clauses, result and referent bounds and the
-- preserved length can all be used at their specified points.
private def ordered : Declaration State Nat :=
  ⟨[⟨fun _ => True,fun s => s.1 > 0⟩,⟨fun s => s.1 > 0,fun _ => True⟩],
   [⟨fun (s,v,t) => t.1 = s.1 ∧ s.1 > 0 ∧ s.2 ≤ 10 ∧ v ≤ 10 ∧ t.2 ≤ 10,
     fun (_,v,_) => v > 0⟩,
    ⟨fun (_,v,_) => v > 0,fun _ => True⟩],
   [fun s => s.1 > 0]⟩

theorem ordered_valid : Valid (generate bounds ordered) := by
  simp [valid_iff, Safe, ordered, Ready, Declaration.contract, Contract.pre,
    Guards.outcome, bounds]
  grind

end Makoto.S1.Defined
