import ArraySteps

/-! Convert valid helper bounds into exact access requirements. Assign
one byte to required formals and zero bytes to the rest. In particular a
bounds check cannot rely on a different slice being nonempty. -/
namespace Makoto.S1.ArrayCall
open Projection

def Shape.First (q : Shape) :=
  q.pos = 0 ∧ q.target ∈ q.needs ∧
  (match q.source with | .get i k => k = 0 ∧ i ∈ q.needs | _ => True)

private def minimal (q : Shape) : Env where
  lists := fun i => List.replicate (if i ∈ q.needs then 1 else 0) 0

variable {q : Shape} {ρ : Env} {c : Context}

private theorem minimal_wf (q : Shape) (a : Arg) (i : Nat) :
    (a.wf i).eval (minimal q) 0 := by
  have ok : (sliceWF (.bv i)).eval (minimal q) 0 := by
    apply (slice_iff (minimal q) i).mpr
    refine ⟨?_,zero_bytes _⟩
    simp only [minimal,List.length_replicate,Word]
    by_cases mem : i ∈ q.needs <;> simp [mem]
  have wordOk : (word 8 (.iv i)).eval (minimal q) 0 :=
    (word_iff _ _ _).mpr (by change Word 8 0; unfold Word; decide)
  have forms : a.wf i = word 8 (.iv i) ∨ a.wf i = sliceWF (.bv i) := by
    cases a <;> simp [Arg.wf]
  rcases forms with h | h <;> rw [h] <;> assumption

private theorem required {i k : Nat}
    (ok : (E.lt (.num k) (.len (.bv i))).eval (minimal q) 0) :
    k = 0 ∧ i ∈ q.needs := by
  change (k : Int) < ↑((minimal q).lists i).length at ok
  simp [minimal] at ok
  split at ok <;> simp_all

theorem Shape.first (h : Valid q.helper) : q.First := by
  let base := (q.args.zipIdx.map fun ((_,a),i) => a.wf i) ++
    (q.needs.map fun i => E.gt (.len (.bv i)) (.num 0))
  have hs : Holds (minimal q) base := by
    apply holds_append.mpr
    constructor
    · intro e mem
      obtain ⟨⟨⟨_,a⟩,i⟩,_,rfl⟩ := List.mem_map.mp mem
      exact minimal_wf _ a i
    · intro e mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      simp [E.eval,minimal,hi,Makoto.Seq.len]
  unfold helper at h
  obtain ⟨a,b⟩ := valid_cons.mp h
  have ok : (E.lt (.num q.pos) (.len (.bv q.target))).eval (minimal q) 0 :=
    a _ hs
  obtain ⟨zero,req⟩ := required ok
  refine ⟨zero,req,?_⟩
  cases src : q.source with
  | value _ | drop _ _ | take _ => trivial
  | get i k =>
    rw [src] at b
    apply required
    apply (valid_cons.mp b).1
    refine holds_append.mpr ⟨hs,?_⟩
    simp [holds_cons,holds_nil,E.eval,minimal,zero,req,Makoto.Seq.len,word]

theorem numbered_holds {xs : Facts} {j : Nat} {k : String}
    (valid : Valid (numbered c j k xs)) (facts : Holds ρ c.facts) : Holds ρ xs := by
  intro e mem
  have member : e ∈ xs.zipIdx.map Prod.fst := by simpa using mem
  obtain ⟨⟨e',i⟩,h,eq⟩ := List.mem_map.mp member
  change e' = e at eq
  subst e'
  exact valid _ (List.mem_map_of_mem h) ρ facts

theorem Shape.established {gs : List Loans.Loan}
    (order : ordered q.start q.steps = true) (facts : Holds ρ q.start.facts)
    (valid : Valid (q.goals gs)) :
    let τ := q.steps.foldl Step.run ρ
    q.First ∧ Agree q.start.vars.length ρ τ ∧ Holds τ q.finalCtx.facts ∧
    Holds τ (pairTerms gs) ∧ Holds τ (q.needs.map (requirement gs)) := by
  simp only [goals,valid_append] at valid
  obtain ⟨⟨⟨helper,steps⟩,pairs⟩,needs⟩ := valid
  obtain ⟨introEq,endFacts⟩ := run_steps order facts steps
  exact ⟨first helper,introEq,endFacts,numbered_holds pairs endFacts,numbered_holds needs endFacts⟩

end Makoto.S1.ArrayCall
