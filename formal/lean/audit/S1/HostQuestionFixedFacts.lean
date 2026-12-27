import HostQuestionFixed

/-! Soundness of the fixed-size status, frame and observation terms.
    The interpretation of the fresh symbol must agree with the host
    observation on the tuple in this call. No property of its bytes
    beyond the host contract is required. -/
namespace Makoto.S1.Raw.Full.HostQuestions.Fixed
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {X : Type} {c : Host.Call X}
  {obs : Host.Observe X} {xs ys fresh : List Int} {z : Int} {args : List Term}
  {op : HostOp} {old current result : Term} {id n : Nat}

theorem sound (facts : HostBuffers.Facts obs c xs ys fresh z)
    (kind : (Host.shape c.op).status = .fixed n)
    (span : (Host.shape c.op).window = .fixed n)
    (before : old.val p ρ = bytes xs) (after : current.val p ρ = bytes ys)
    (code : result.val p ρ = .int z) (read : ρ (.free id byteSlice) = bytes fresh)
    (agrees : Meaning.value (slot p op) ((chain args).val p ρ).children =
      bytes (HostBuffers.integers (obs c.op c.inputs))) :
    ∀ t ∈ terms p op n old current result (.var (.free id byteSlice)) args, t.holds p ρ := by
  intro t h
  simp only [terms,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
  rcases h with rfl | h | rfl
  · have ok := facts.range
    rw [kind] at ok
    simp only [Host.success] at ok
    simp only [status,Term.holdsOr,Term.holdsAnd,Term.holdsLe,Term.holdsEq,code,
      Term.valInt,Image.numInt]
    exact ok.imp_right (congrArg Image.int)
  · have ends : HostBuffers.span c xs = (0,(n : Int)) := by
      simp [HostBuffers.span,span,Host.endpoints]
    exact windowSound (lo := .int 0) (hi := .int n) facts (congrArg Prod.fst ends.symm)
      (congrArg Prod.snd ends.symm) before after (by simp [code]) read t h
  · simp only [written,Term.holdsImp,Term.holdsLe,Term.valInt,code,Image.numInt,
      Term.holdsEq,Term.valVar,read,Term.valApp,agrees]
    exact fun ok => congrArg bytes (facts.observed (by rw [span]; rfl) ok)


omit [Meaning] in
theorem expanded {site first : Nat} {ts : List Term} {after : List (Option Term)}
    {targets : Calls.Targets} {clauses hypotheses : List Term} {binders : List Var}
    (ok : expand p op site first ts after result targets clauses = some (binders,hypotheses)) :
    ∃ i l n old current args,
      HostDispatch.response op = (.fixed n,.fixed n) ∧ op ∈ operations ∧
      targets = [(i,some ⟨l,[]⟩)] ∧ ts[i]? = some old ∧ after[i]? = some (some current) ∧
      tuple op ts = some args ∧ i = args.length ∧
      binders = [⟨first,byteSlice,.window site⟩] ∧
      hypotheses = terms p op n old current result (.var (.free first byteSlice)) args := by
  unfold expand at ok
  split at ok <;> try contradiction
  rename_i n k shape
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,⟨eq,incl⟩,rest⟩ := ok
  subst k
  split at rest <;> try contradiction
  rename_i i l
  simp only [Option.bind_eq_some_iff,Static.guarded] at rest
  obtain ⟨args,got,_,size,a,before,x,read,rest⟩ := rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Static.guarded] at rest
  obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := rest
  cases eq
  exact ⟨i,l,n,a,_,args,shape,incl,rfl,before,read,got,size,rfl,rfl⟩

theorem generated {site first i l : Nat} {ts : List Term} {afterSlots : List (Option Term)}
    {targets : Calls.Targets} {clauses hypotheses : List Term} {binders : List Var}
    (ok : expand p op site first ts afterSlots result targets clauses = some (binders,hypotheses))
    (which : c.op = HostDispatch.record op)
    (facts : HostBuffers.Facts obs c xs ys fresh z)
    (target : targets = [(i,some ⟨l,[]⟩)]) (input : ts[i]? = some old)
    (output : afterSlots[i]? = some (some current)) (used : tuple op ts = some args)
    (before : old.val p ρ = bytes xs) (after : current.val p ρ = bytes ys)
    (code : result.val p ρ = .int z) (read : ρ (.free first byteSlice) = bytes fresh)
    (agrees : Meaning.value (slot p op) ((chain args).val p ρ).children =
      bytes (HostBuffers.integers (obs c.op c.inputs))) :
    ∀ t ∈ hypotheses, t.holds p ρ := by
  obtain ⟨j,k,m,a,b,ins,shape,_,atIndex,src,dst,found,_,_,rfl⟩ := expanded ok
  rw [target] at atIndex
  cases atIndex
  rw [input] at src
  rw [output] at dst
  rw [used] at found
  cases src
  cases dst
  cases found
  apply sound facts _ _ before after code read agrees
  all_goals rw [which,HostDispatch.shapeRecord,HostDispatch.shape,shape]
#print axioms generated

#print axioms expanded
#print axioms sound
end Makoto.S1.Raw.Full.HostQuestions.Fixed
