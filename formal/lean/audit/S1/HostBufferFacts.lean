import HostBufferInputs
import HostScalarState

/-! Give the generator's three fresh names their values from the
    completed call. Even a failing call can change a valid window.
    For an invalid window the written list need not have a bounded
    length, and the final referent is the unchanged old buffer. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {s out : Store} {σ : Sym} {ρ : Valuation}
  {a : HostLive.Site} {args : List Arg} {ts ws clauses more : List Term} {old : Term}
  {i l n site : Nat} {ℓ : Nat → Nat} {obs : Host.Observe Inputs} {r : Host.Reply}
  {after : List (Option Term)} {binders : List Var}

def byteImage (bs : Host.Bytes) := bytes (HostBuffers.integers bs)

def assignBuffer (ρ : Valuation) (n : Nat) (z : Int) (bs written : Host.Bytes) : Valuation :=
  ((ρ.with (.free n (.Int .I64)) (.int z)).with (.free (n+1) byteSlice)
    (byteImage bs)).with (.free (n+2) byteSlice) (byteImage written)

theorem byteImageLength (bs : Host.Bytes) : (byteImage bs).children.length = bs.length := by
  simp [byteImage,bytes,HostBuffers.integers]

theorem byteFit (bs : Host.Bytes) {strict : Bool}
    (bound : strict = true → bs.length ≤ most p (.Int .U8)) :
    Fit p strict byteSlice (byteImage bs) := by
  refine .slice (fun yes => by simpa [HostBuffers.integers] using bound yes) ?_
  intro x inside
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp inside
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  have lt := b.isLt
  exact .int fun _ => by simp [Data.inRange,Data.signed,Data.bits]; omega

theorem byteEncoded (bs : Host.Bytes) : image (HostLive.encode bs) = byteImage bs := by
  simp [byteImage,bytes,HostBuffers.integers,HostLive.encode,image,number,label,Function.comp_def]

variable [Meaning]

theorem bytesSeen (bs : Host.Bytes) : Sees (byteImage bs) (HostLive.encode bs) := by
  rw [← byteEncoded]
  apply children (l := .list) rfl
  intro i v at'
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. |>.symm.trans at')
  simp only [number,image,label,Option.getD_some]
  exact scalar (k := .number b.val .U8) (l := .int b.val) rfl

theorem oldBytes {bs : Host.Bytes} (sim : Sim p f ρ σ.cur s) (known : σ.at l = some old)
    (slot : s.locals[l]? = some (HostLive.encode bs)) :
    old.val p ρ = byteImage bs := by
  obtain ⟨_,_,_,found,_,seen⟩ := sim l old known
  rw [slot] at found
  cases found
  exact (seesImage seen (by simp [HostLive.encode,Value.live,Value.every,number,filled])).trans (byteEncoded bs)

omit [Meaning] in
theorem bufferLengthBound {bs : Host.Bytes} (fit : Fit p true byteSlice (byteImage bs)) :
    bs.length ≤ most p (.Int .U8) := by
  cases fit with
  | slice len _ => simpa [HostBuffers.integers] using len rfl

theorem assignBufferAgree (ρ : Valuation) (n : Nat) (z : Int) (bs written : Host.Bytes) :
    Agree n ρ (assignBuffer ρ n z bs written) :=
  ((Agree.refl.fresh (Nat.le_refl _)).fresh (Nat.le_succ _)).fresh (by omega)

theorem assignBufferTyped (fine : Typed p ρ) (n : Nat) (z : Int) (bs written : Host.Bytes) :
    Typed p (assignBuffer ρ n z bs written) :=
  ((fine.with (.int (by simp))).with (byteFit bs (by simp))).with (byteFit written (by simp))

theorem bufferStatus (p : Schema.Program) (ρ : Valuation) (n : Nat) (z : Int) (bs written : Host.Bytes) :
    (answer n).val p (assignBuffer ρ n z bs written) = .int z := by
  simp [answer,assignBuffer,Valuation.with]

theorem bufferFinal (p : Schema.Program) (ρ : Valuation) (n : Nat) (z : Int) (bs written : Host.Bytes) :
    (Term.var (.free (n+1) byteSlice)).val p (assignBuffer ρ n z bs written) = byteImage bs := by
  simp [assignBuffer,Valuation.with]

omit [Meaning] in
theorem bufferFresh (ρ : Valuation) (n : Nat) (z : Int) (bs written : Host.Bytes) :
    assignBuffer ρ n z bs written (.free (n+2) byteSlice) = byteImage written := by
  simp [assignBuffer,Valuation.with]

def learnedBytes (n : Nat) (ws : List Term) (old : Term) (more : List Term) : List Term :=
  [(answer n).range .I64] ++ (ws ++ [(Term.var (.free (n+1) byteSlice)).len.eq old.len]) ++ more

/-- All status, type, length and frame hypotheses learned before
    renaming the caller's two destinations. -/
theorem bufferLearned
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args []) (readArg p f s) a)
    (sig : HostSignatures.accepts a.op g = true)
    (target : muts 0 args = [(i,some ⟨l,[]⟩)])
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts)
    (input : ts[i]? = some old)
    (output : after[i]? = some (some (.var (.free (n+1) byteSlice))))
    (checked : wf p byteSlice (.var (.free (n+1) byteSlice)) = some ws)
    (expanded : expand a.op site (n+2) ts after (answer n) [(i,some ⟨l,[]⟩)] clauses =
      some (binders,more))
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
  · exact generated expanded rfl facts (bufferArguments prior.sim ready read)
      rfl input output before now status (bufferFresh ..) t his

#print axioms bufferLearned
end Makoto.S1.Raw.Full.HostQuestions
