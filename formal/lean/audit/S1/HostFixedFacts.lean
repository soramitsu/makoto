import HostFixedInputs

/-! Fixed responses use the same caller and final-referent model.
    The extra fact on success is interpreted through the observation
    function on the actual tuple, independent of the written buffer. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g : Func} {s : Store} {σ : Sym} {ρ : Valuation}
  {a : HostLive.Site} {args : List Arg} {ts ws clauses more tupleArgs : List Term} {old : Term}
  {i l n site : Nat} {ℓ : Nat → Nat} {obs : Host.Observe Inputs} {r : Host.Reply}
  {after : List (Option Term)} {binders : List Var}

theorem fixedLearned
    (agreement : Fixed.Agrees p obs)
    (included : a.op ∈ Fixed.operations)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args []) (readArg p f s) a)
    (sig : HostSignatures.accepts a.op g = true)
    (target : muts 0 args = [(i,some ⟨l,[]⟩)])
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts)
    (input : ts[i]? = some old)
    (output : after[i]? = some (some (.var (.free (n+1) byteSlice))))
    (checked : wf p byteSlice (.var (.free (n+1) byteSlice)) = some ws)
    (expanded : Fixed.expand p a.op site (n+2) ts after (answer n) [(i,some ⟨l,[]⟩)] clauses =
      some (binders,more))
    (used : Fixed.tuple a.op ts = some tupleArgs)
    (low : σ.low n = true) (state : Holds p f ℓ ρ σ s)
    (done : Host.Admitted obs a.call a.initial r) :
    let ys := (Host.applyReply a.call a.initial r).buf
    let ρ' := assignBuffer ρ n r.status ys r.written
    a.slot = some l ∧ σ.at l = some old ∧
    (∃ d, f.locals[l]? = some d ∧ Fit p true d.ty (byteImage ys)) ∧
    (∀ t ∈ learnedBytes n ws old more, t.holds p ρ') := by
  intro ys ρ'
  obtain ⟨sel,_,arg⟩ := bufferSelected ready target
  obtain ⟨known,d,decl,lend⟩ := bufferPassed read arg input (bufferDeclared ready sig i l target)
  have same : Agree n ρ ρ' := assignBufferAgree ..
  have fine : Typed p ρ' := assignBufferTyped state.fine n r.status ys r.written
  have prior := state.move low same fine
  have before := oldBytes prior.sim known (ready.source l sel).1
  obtain ⟨c,_,loc,_,fit,_⟩ := prior.sim l old known
  rw [decl] at loc
  cases loc
  rw [before] at fit
  have len : ys.length = a.old.length := (Host.frame done).1
  have new : Fit p true byteSlice (byteImage ys) :=
    byteFit ys (fun _ => len ▸ bufferLengthBound (lent lend fit))
  have keep : (byteImage ys).children.length = (byteImage a.old).children.length := by
    rw [byteImageLength,byteImageLength,len]
  have now : (Term.var (.free (n+1) byteSlice)).val p ρ' = byteImage ys := bufferFinal ..
  have status : (answer n).val p ρ' = .int r.status := bufferStatus ..
  have facts := HostBuffers.hostFacts done
  refine ⟨sel,known,⟨d,decl,unlent lend fit new (fun _ _ => keep)⟩,?_⟩
  intro t inside
  simp only [learnedBytes,List.mem_append,List.mem_singleton] at inside
  rcases inside with (rfl | (his | rfl)) | his
  · rw [rangeHolds,status,Image.numInt]
    have signed : -9223372036854775808 ≤ r.status ∧ r.status ≤ 9223372036854775807 := done.1.1
    simp [Data.inRange,Data.signed,Data.bits]
    omega
  · exact wfHolds checked rfl (by rw [now]; exact new) t his
  · rw [Term.holdsEq,Term.valLen,Term.valLen,now,before,keep]
  · refine Fixed.generated expanded rfl facts rfl input output used before now status
      (bufferFresh ..) ?_ t his
    rw [Fixed.tupleValue prior ready read used]
    exact agreement a.op included a.call.inputs

#print axioms fixedLearned
end Makoto.S1.Raw.Full.HostQuestions
