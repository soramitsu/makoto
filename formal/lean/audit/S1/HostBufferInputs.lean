import HostScalarInputs

/-! The symbolic exclusive loan selects the exact live output. The
    count and offset terms read the same machine words as dispatch. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {s : Store} {σ : Sym} {ρ : Valuation}
  {a : HostLive.Site} {args : List Arg} {ts : List Term} {v : Term} {i l n : Nat}
  {bs : Host.Bytes} {ℓ : Nat → Nat}

private theorem exclusiveAt {k : Nat} {q : Schema.Place} (target : (i,some q) ∈ muts k args) :
    ∃ j, i = k+j ∧ args[j]? = some (.Mut q) := by
  induction args generalizing k with
  | nil => simp [muts] at target
  | cons x xs ih =>
    rw [show muts k (x::xs) = muts k [x] ++ muts (k+1) xs from by cases x <;> rfl] at target
    rcases List.mem_append.mp target with first | rest
    · cases x <;> simp [muts] at first
      obtain ⟨rfl,rfl⟩ := first
      exact ⟨0,rfl,rfl⟩
    · obtain ⟨j,eq,idx⟩ := ih rest
      exact ⟨j+1,by omega,idx⟩

private theorem bufferAt {xs : List Actual}
    (actual : args.mapM (readArg p f s) = some xs) (held : args[i]? = some (.Mut ⟨l,[]⟩)) :
    ∃ bs, xs[i]? = some (.buffer l bs) := by
  induction args generalizing i xs with
  | nil => simp at held
  | cons x args ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at actual
    obtain ⟨y,first,ys,next,rfl⟩ := actual
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at held
      subst x
      simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at first
      obtain ⟨_,_,bs,_,rfl⟩ := first
      exact ⟨_,rfl⟩
    | succ j => exact ih (i:=j) (xs:=ys) next held

theorem bufferSelected
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (readArg p f s) a)
    (target : muts 0 args = [(i,some ⟨l,[]⟩)]) :
    a.slot = some l ∧ a.actuals[i]? = some (.buffer l a.old) ∧
      args[i]? = some (.Mut ⟨l,[]⟩) := by
  obtain ⟨j,eq,arg⟩ := exclusiveAt
    (show (i,some ⟨l,[]⟩) ∈ muts 0 args by rw [target]; exact .head _)
  rw [Nat.zero_add] at eq
  subst j
  obtain ⟨_,call,ok,_⟩ := ready.arguments
  cases call
  obtain ⟨bs,idx⟩ := bufferAt ok arg
  have member : (l,bs) ∈ a.actuals.filterMap Actual.output :=
    List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? idx,rfl⟩
  have sel := ready.output
  unfold selectOutput at sel
  split at sel <;> try contradiction
  · rename_i empty
    rw [empty] at member
    contradiction
  · rename_i j ys list
    rw [list,List.mem_singleton] at member
    cases member
    simp only [Option.some.injEq,Prod.mk.injEq] at sel
    exact ⟨sel.1.symm,by rw [← sel.2]; exact idx,arg⟩

theorem bufferDeclared
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (readArg p f s) a)
    (sig : HostSignatures.accepts a.op g = true)
    (i l : Nat) (target : muts 0 args = [(i,some ⟨l,[]⟩)]) :
    ∃ d, g.locals[i]? = some d ∧ d.ty = byteSlice := by
  have idx := (bufferSelected ready target).2.1
  have typed := (HostSignatures.exactSignature sig).2.2.2.2.2
  have hit : (g.locals.map LocalDecl.ty)[i]? = some byteSlice := by
    rw [typed,← ready.layout,List.getElem?_map,List.getElem?_map,idx]
    rfl
  rw [List.getElem?_map] at hit
  exact Option.map_eq_some_iff.mp hit

theorem bufferPassed
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts)
    (held : args[i]? = some (.Mut ⟨l,[]⟩)) (atTerm : ts[i]? = some v)
    (decl : ∃ d, g.locals[i]? = some d ∧ d.ty = byteSlice) :
    σ.at l = some v ∧ ∃ d, f.locals[l]? = some d ∧ lends p d.ty byteSlice = true := by
  obtain ⟨mode,passed⟩ := inputAt read held atTerm
  obtain ⟨d,here,ty⟩ := decl
  cases mode <;> simp only [pass,Goal.passes,Goal.place,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists,
    Goal.project,Prod.mk.injEq,Static.guarded,Nat.zero_add,here,Option.any_some,ty,reduceCtorEq] at passed
  obtain ⟨_,_,⟨c,loc,x,slot,rfl,rfl⟩,_,lend,rfl⟩ := passed
  exact ⟨slot,c,loc,lend⟩

private theorem startLive
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (readArg p f s) a) (shape : (Host.shape a.call.op).window = .offset) :
    a.actuals[2]? = some (.scalar .Usize a.call.start) := by
  have idx : startIndex a.op = some 2 := by
    change (Host.shape (HostDispatch.record a.op)).window = .offset at shape
    generalize a.op = op at shape ⊢
    cases op <;> first | rfl | contradiction
  obtain ⟨z,slot,num⟩ := startActual ready.layout idx
  have fits := ready.scalarValid slot
  have nonneg : 0 ≤ z := by
    simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed] at fits
    omega
  change a.call.start = z.toNat at num
  rw [num,Int.toNat_of_nonneg nonneg]
  exact slot

private theorem countLive
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (readArg p f s) a) (idx : countIndex a.op = some i) :
    a.actuals[i]? = some (.scalar .Usize a.call.n) := by
  obtain ⟨z,slot,num⟩ := countActual ready.layout idx
  have fits := ready.scalarValid slot
  have nonneg : 0 ≤ z := by
    simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed] at fits
    omega
  change a.call.n = z.toNat at num
  rw [num,Int.toNat_of_nonneg nonneg]
  exact slot

theorem bufferArguments [Meaning] (sim : Goal.Sim p f ρ σ.cur s)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
      (readArg p f s) a)
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts) :
    arguments p ρ ts a.call := by
  unfold arguments
  cases h : (Host.shape a.call.op).window <;> try trivial
  · constructor
    · intro v found
      rw [scalarValue sim ready read (startLive ready h) found,Image.numInt]
    · intro v found
      have idx : countIndex a.op = some 3 := by
        change (Host.shape (HostDispatch.record a.op)).window = .offset at h
        generalize a.op = op at h ⊢
        cases op <;> first | rfl | contradiction
      rw [scalarValue sim ready read (countLive ready idx) found,Image.numInt]
  · intro v found
    have idx : countIndex a.op = some 1 := by
      change (Host.shape (HostDispatch.record a.op)).window = .count at h
      generalize a.op = op at h ⊢
      cases op <;> first | rfl | contradiction
    rw [scalarValue sim ready read (countLive ready idx) found,Image.numInt]

#print axioms bufferSelected
#print axioms bufferDeclared
#print axioms bufferPassed
#print axioms bufferArguments
end Makoto.S1.Raw.Full.HostQuestions
