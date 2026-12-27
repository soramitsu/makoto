import EchoProgram

/-! Use the same function-question priority as the Windows transcript.
    Preserve order and multiplicity. Reject every extra or omitted body,
    even a closure for which the accepted walk has no obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoProgram
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def counts : List (Nat × Nat) :=
  [(5,23),(6,27),(7,20),(8,3),(9,4),(10,1),(11,1),(12,9),
   (13,2),(14,0),(15,3),(16,10),(17,40),(18,8),(19,5),(20,33)]

def picked (p : Schema.Program) (f : Func) : Option (List Obligation) :=
  match HostQuestions.goals p f with
  | some rows => some rows
  | none => (PairQuestions.goals p f).map fun rows => rows.map (·.goal)

def collect (p : Schema.Program) : Option (List (Nat × List Obligation)) :=
  (p.fns.zipIdx.filter fun (f,_) => f.body.isSome).mapM fun (f,i) => do
    let rows ← picked p f
    guard (rows.all fun r => !(r.cls == .lemmaLaw))
    return (i,rows)

def shape (p : Schema.Program) : Bool :=
  p.entry == some 10 &&
    (collect p).any (fun xs => decide (xs.map (fun (i,rs) => (i,rs.length)) = counts)) &&
    EchoSelection.slots.all fun i => p.fns[i]?.any fun f => (Goal.goals p f).isSome

variable {p : Schema.Program} {f : Func} {i : Nat} {gs : List Obligation}

structure Table (p : Schema.Program) : Prop where
  entry : p.entry = some 10
  rows : ∃ xs, collect p = some xs ∧ xs.map (fun (j,rs) => (j,rs.length)) = counts ∧
    (xs.map Prod.snd).flatten.length = 189
  each : ∀ j g, p.fns[j]? = some g → g.body.isSome = true →
    ∃ rs, picked p g = some rs ∧ (j,rs.length) ∈ counts ∧ ∀ r ∈ rs, (r.cls == .lemmaLaw) = false
  ordinary : ∀ j ∈ EchoSelection.slots, ∀ g, p.fns[j]? = some g → (Goal.goals p g).isSome = true

private theorem total (xs : List (Nat × List Obligation)) :
    (xs.map Prod.snd).flatten.length = ((xs.map (fun (j,rs) => (j,rs.length))).map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.length_append,List.sum_cons,ih]

private theorem included {xs : List (Func × Nat)} {ys : List (Nat × List Obligation)}
    (ok : xs.mapM (fun (g,j) => do
      let rows ← picked p g
      guard (rows.all fun r => !(r.cls == .lemmaLaw))
      return (j,rows)) = some ys)
    (mem : (f,i) ∈ xs) :
    ∃ rs, picked p f = some rs ∧ (i,rs) ∈ ys ∧ ∀ r ∈ rs, (r.cls == .lemmaLaw) = false := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨g,j⟩ := x
    rw [List.mapM_cons] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Static.guarded] at ok
    obtain ⟨_,⟨rs,ready,_,check,rfl⟩,tail,rest,rfl⟩ := ok
    simp only [List.all_eq_true,Bool.not_eq_true'] at check
    rcases List.mem_cons.mp mem with eq | more
    · cases eq
      exact ⟨rs,ready,List.mem_cons_self,check⟩
    · obtain ⟨rows,one,two,three⟩ := ih rest more
      exact ⟨rows,one,List.mem_cons_of_mem _ two,three⟩

theorem table (ok : shape p = true) : Table p := by
  simp only [shape,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨entry,xs,run,labels⟩,ordinary⟩ := ok
  refine ⟨entry,⟨xs,run,labels,?_⟩,?_,?_⟩
  · rw [total,labels]; decide
  · intro j g slot body
    have inside : (g,j) ∈ p.fns.zipIdx.filter (fun (f,_) => f.body.isSome) :=
      List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,body⟩
    obtain ⟨rs,one,two,three⟩ := included run inside
    refine ⟨rs,one,?_,three⟩
    rw [← labels]
    exact List.mem_map.mpr ⟨(j,rs),two,rfl⟩
  · intro j mem g fn
    obtain ⟨h,slot,yes⟩ := ordinary j mem
    rw [fn] at slot
    cases slot
    exact yes

#print axioms table
end Makoto.S1.HostLive.StaticFlow.EchoProgram
