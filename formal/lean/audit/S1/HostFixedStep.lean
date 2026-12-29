import HostFixedFacts
import HostFixedShape
import HostBufferStep

/-! A fixed-output call leaves the same caller state as other buffer
    operations. On success the generated observation equation holds for
    the actual arguments and this call's reserved interpretation slot. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {s out : Store} {σ : Sym}
  {entry : List (Option Term)} {site n l dst : Nat} {vers : List Nat}
  {o : Out} {a : HostLive.Site} {ℓ : Nat → Nat} {ρ : Valuation} {obs : Host.Observe Inputs}
  {k : StmtKind} {original : Option Func} {sp : Schema.Span}
  {r : Host.Reply} {w u : Effects.World}
  {args : List Arg} {names : List Var} {learned eqs : List Term}

/-- Each changed destination can be read by its new version if the
    symbolic vector has an entry for every declared local. -/
theorem installedVersion {j : Nat} {d : LocalDecl} (decl : f.locals[j]? = some d)
    (member : j ∈ bufferIds l dst) (width : σ.cur.length = f.locals.length) :
    (bufferNext f σ n dst l args names learned eqs).at j =
      some (.var (.free (n+3+(bufferIds l dst).idxOf j) d.ty)) := by
  have size : ((σ.moved (valued args)).cur.set l none).length = f.locals.length := by
    have len := (bufferWidth f σ n dst l args names learned eqs).trans width
    simpa [bufferNext,installed] using len
  have lt : j < ((σ.moved (valued args)).cur.set l none).length := by
    rw [size]
    exact (List.getElem?_eq_some_iff.mp decl).choose
  simp only [bufferNext,Sym.at,installed,List.getElem?_map,List.getElem?_zipIdx,
    List.getElem?_eq_getElem lt,Option.map_some,Nat.zero_add,List.contains_eq_mem,
    member,decide_true,if_true,Option.join_some,renamed,decl]

variable [Meaning]

theorem fixedStep
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (included : a.op ∈ Fixed.operations)
    (agreement : Fixed.Agrees p obs)
    (state : Holds p f ℓ ρ σ s)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    ∃ l τ, BufferResult p f ℓ σ ρ n a o out (Host.applyReply a.call a.initial r) r.written l τ := by
  have ready := HostLive.prepared prep
  obtain ⟨args,rfl,_⟩ := ready.arguments
  obtain ⟨g,fn,sig,_⟩ := ready.signature
  obtain ⟨low,ok⟩ := scalarGenerated fn sig accepted
  obtain ⟨i,l,ts,old,ws,after,binders,clauses,more,eqs,names,tupleArgs,target,read,input,output,
    checked,expanded,tuple,equal,next,used,exits,goals,small⟩ :=
      fixedShape sig included (bufferDeclared ready sig) ok
  have safe := HostLive.safe prep done
  obtain ⟨sel,known,typed',held⟩ := fixedLearned agreement included ready sig target read input
    output checked expanded tuple low state ((HostLive.completed prep).mp done).1
  have model := bufferState low state ready sel known typed' safe.store safe.signed small held
    equal args names
  have diff := (ready.source l sel).2
  let t := Host.applyReply a.call a.initial r
  have keep : Agree (n+3) (assignBuffer ρ n t.status t.buf r.written)
      (withVersions ρ f n a.dst l t r.written) := .fill
  refine ⟨l,_,sel,diff,used,exits,goals,next,bufferLowNext low small equal,versionsAgree ..,
    model,(keep.1 (n+2) byteSlice (by omega)).symm.trans (bufferFresh ..),safe.store.status,
    safe.store.buffer _ sel,safe.store.bufferLength,bufferWidth ..,?_⟩
  intro width
  obtain ⟨_,decl,_⟩ := scalarDeclared ready.destination
  obtain ⟨_,buf,_⟩ := typed'
  refine ⟨_,_,installedVersion decl (bufferId.mpr (.inr rfl)) width,
    installedVersion buf (bufferId.mpr (.inl rfl)) width,?_,?_⟩
  · obtain ⟨_,_,_,slot,_,seen⟩ := model.sim a.dst _
      (installedVersion decl (bufferId.mpr (.inr rfl)) width)
    rw [safe.store.status] at slot
    cases slot
    exact seesNumber seen
  · exact oldBytes model.sim (installedVersion buf (bufferId.mpr (.inl rfl)) width)
      (safe.store.buffer _ sel)

#print axioms fixedStep
end Makoto.S1.Raw.Full.HostQuestions
