import HostMixedWindows

/-! Derive the complete function inventory from the accepted TLS
    program. Keep the ordinary walk for the helper at slot five.
    The remaining four functions require the host extension. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Tls
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {code : List Stmt} {rs : List Obligation} {i n : Nat}

abbrev Rows := List (Nat × List Obligation)
def counts : List (Nat × Nat) := [(5,13),(6,1),(7,17),(8,31),(9,37)]

def one (p : Schema.Program) (i : Nat) : Option (Nat × List Obligation) := do
  let f ← p.fns[i]?
  guard f.body.isSome
  return (i,← HostQuestions.goals p f)

structure Item (p : Schema.Program) (i : Nat) (rs : List Obligation) : Prop where
  source : ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
    HostQuestions.goals p f = some rs ∧ Goal.goals p f = (if i = 5 then some rs else none)
  valid : ∀ m : Meaning, @Wrapper.AllGoals m p rs

theorem Item.trace (h : Item p i rs) : one p i = some (i,rs) := by
  obtain ⟨f,code,slot,body,hit,_⟩ := h.source
  simp [one,slot,body,hit,guard]

theorem extended (different : i ≠ 5)
    (slot : p.fns[i]? = some f) (body : f.body = some code)
    (absent : Goal.goals p f = none)
    (ordered : HostQuestions.goals p f = some (rs.mergeSort Obligation.before))
    (size : rs.length = n) (valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rs) :
    ∃ rows, rows.length = n ∧ Item p i rows := by
  refine ⟨_,(List.mergeSort_perm rs Obligation.before).length_eq.trans size,
    ⟨f,code,slot,body,ordered,by rw [if_neg different,absent]⟩,?_⟩
  intro m g mem
  exact @valid m g ((List.mergeSort_perm _ _).mem_iff.mp mem)

theorem included (base : Meaning) (bundle : TlsCalls.Release p) (member : (i,n) ∈ counts) :
    ∃ rows, rows.length = n ∧ Item p i rows := by
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h <;> cases h
  · obtain ⟨f,code,gs,proof⟩ := bundle.tls.leaf
    have leaf := @proof base
    exact ⟨gs,leaf.count,⟨f,code,leaf.fn,leaf.body,HostQuestions.retains p f leaf.generated,
      leaf.generated⟩,fun m => (@proof m).valid⟩
  · obtain ⟨_,_,_,r⟩ := bundle.tls.caller
    exact extended (by decide) r.fn r.body r.absent r.ordered r.size r.valid
  · obtain ⟨_,_,_,r⟩ := bundle.upgrade
    exact extended (by decide) r.fn r.body r.absent r.ordered r.size r.valid
  · obtain ⟨_,_,_,r⟩ := bundle.serve
    exact extended (by decide) r.fn r.body r.absent r.ordered r.size r.valid
  · obtain ⟨_,_,_,r⟩ := bundle.main
    exact extended (by decide) r.fn r.body r.absent r.ordered r.size r.valid

def labels (xs : Rows) := xs.map fun (k,gs) => (k,gs.length)

theorem assemble {ks : List (Nat × Nat)}
    (all : ∀ i n, (i,n) ∈ ks → ∃ rows, rows.length = n ∧ Item p i rows) :
    ∃ xs, (ks.map Prod.fst).mapM (one p) = some xs ∧ labels xs = ks ∧
      ∀ i rs, (i,rs) ∈ xs → Item p i rs := by
  induction ks with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons k ks ih =>
    obtain ⟨i,n⟩ := k
    obtain ⟨rs,size,head⟩ := all i n List.mem_cons_self
    obtain ⟨xs,made,tail,valid⟩ := ih (fun j m h => all j m (List.mem_cons_of_mem _ h))
    refine ⟨(i,rs)::xs,?_,?_,?_⟩
    · simp [List.mapM_cons,head.trace,made]
    · change (i,rs.length) :: labels xs = _
      rw [size,tail]
    · intro j gs inside
      rcases List.mem_cons.mp inside with eq|more
      · cases eq;exact head
      exact valid j gs more

theorem complete {xs : Rows} (cover : TlsCover.Cover p) (shape : labels xs = counts)
    (all : ∀ j gs, (j,gs) ∈ xs → Item p j gs) (slot : p.fns[i]? = some f) :
    f.body.isSome = true ↔ ∃ gs, (i,gs) ∈ xs ∧ HostQuestions.goals p f = some gs := by
  constructor
  · intro present
    obtain ⟨_,body⟩ := Option.isSome_iff_exists.mp present
    have here : i ∈ counts.map Prod.fst := by
      rcases cover.bodies i f _ slot body with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [← shape,labels,List.map_map] at here
    obtain ⟨⟨j,gs⟩,mem,eq⟩ := List.mem_map.mp here
    change j = i at eq
    subst j
    obtain ⟨g,_,found,_,gen,_⟩ := (all i gs mem).source
    cases Option.some.inj (slot.symm.trans found)
    exact ⟨gs,mem,gen⟩
  · rintro ⟨gs,mem,_⟩
    obtain ⟨g,_,found,body,_⟩ := (all i gs mem).source
    cases Option.some.inj (slot.symm.trans found)
    exact Option.isSome_iff_exists.mpr ⟨_,body⟩

#print axioms Item.trace
#print axioms extended
#print axioms included
#print axioms assemble
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Tls
