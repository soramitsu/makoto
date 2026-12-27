import HostBufferState
import HostBufferLow

/-! A completed call with a single H3 write window supplies a model
    of the generated statement's successor, including its fresh list. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {s out : Store} {σ : Sym}
  {entry : List (Option Term)} {site n l dst : Nat} {vers : List Nat}
  {o : Out} {a : HostLive.Site} {ℓ : Nat → Nat} {ρ : Valuation} {obs : Host.Observe Inputs}
  {k : StmtKind} {original : Option Func} {sp : Schema.Span}
  {r : Host.Reply} {w u : Effects.World} {t : Host.State} {written : Host.Bytes}
  {args : List Arg} {names : List Var} {learned eqs : List Term}

variable [Meaning]

private theorem bufferSlots
    (equal : ([(l,bufferTerm (n+1)),(dst,answer n)] : List (Nat × Term)).mapM
      (fun (j,x) => (renamed f (n+3) (bufferIds l dst) j).map (·.eq x)) = some eqs)
    (diff : l ≠ dst) (width : σ.cur.length = f.locals.length) :
    let τ := bufferNext f σ n dst l args names learned eqs
    let ρ' := withVersions ρ f n dst l t written
    ∃ x y, τ.at dst = some x ∧ τ.at l = some y ∧
      x.val p ρ' = .int t.status ∧ y.val p ρ' = byteImage t.buf := by
  intro τ ρ'
  have size : ((σ.moved (valued args)).cur.set l none).length = f.locals.length := by
    have len := (bufferWidth f σ n dst l args names learned eqs).trans width
    simpa [bufferNext,installed] using len
  have at' (j : Nat) (member : j ∈ bufferIds l dst) {v : Term}
      (named : renamed f (n+3) (bufferIds l dst) j = some v) : τ.at j = some v := by
    have decl := (Option.map_eq_some_iff.mp named).choose_spec.1
    have lt : j < ((σ.moved (valued args)).cur.set l none).length := by
      rw [size]
      exact (List.getElem?_eq_some_iff.mp decl).choose
    rw [show τ.at j = ((installed f (n+3) (bufferIds l dst)
      ((σ.moved (valued args)).cur.set l none))[j]?).join from rfl]
    simp only [installed,List.getElem?_map,List.getElem?_zipIdx,
      List.getElem?_eq_getElem lt,Option.map_some,Nat.zero_add,List.contains_eq_mem,
      member,decide_true,if_true,Option.join_some,named]
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Option.map_eq_some_iff] at equal
  obtain ⟨_,⟨buf,bnamed,_⟩,_,⟨_,⟨res,rnamed,_⟩,_⟩,_⟩ := equal
  have left : l ∈ bufferIds l dst := bufferId.mpr (.inl rfl)
  have right : dst ∈ bufferIds l dst := bufferId.mpr (.inr rfl)
  refine ⟨res,buf,at' _ right rnamed,at' _ left bnamed,?_,?_⟩
  · dsimp only [ρ',withVersions]
    rw [renamedVal rnamed right,bufferValue,if_neg (Ne.symm diff)]
  · dsimp only [ρ',withVersions]
    rw [renamedVal bnamed left,bufferValue,if_pos rfl]

structure BufferResult (p : Schema.Program) (f : Func) (ℓ : Nat → Nat) (σ : Sym)
    (ρ : Valuation) (n : Nat) (a : HostLive.Site) (o : Out) (out : Store)
    (t : Host.State) (written : Host.Bytes) (l : Nat) (τ : Sym) : Prop where
  selected : a.slot = some l
  separate : l ≠ a.dst
  used : o.used = 5
  exits : o.exits = []
  goals : o.goals = []
  next : o.next = some τ
  low : τ.low (n+5) = true
  same : Agree n ρ (withVersions ρ f n a.dst l t written)
  model : Holds p f ℓ (withVersions ρ f n a.dst l t written) τ out
  fresh : withVersions ρ f n a.dst l t written (.free (n+2) byteSlice) = byteImage written
  status : out.locals[a.dst]? = some (number t.status .I64)
  buffer : out.locals[l]? = some (HostLive.encode t.buf)
  length : t.buf.length = a.old.length
  width : τ.cur.length = σ.cur.length
  terms : σ.cur.length = f.locals.length →
    ∃ x y, τ.at a.dst = some x ∧ τ.at l = some y ∧
      x.val p (withVersions ρ f n a.dst l t written) = .int t.status ∧
      y.val p (withVersions ρ f n a.dst l t written) = byteImage t.buf

theorem bufferStep
    (accepted : HostQuestions.stmt p f entry original ⟨k,site,sp⟩ n vers σ = some o)
    (prep : HostLive.prepare p f s k = some a)
    (regular : regularWindow (HostDispatch.response a.op).2 = true)
    (state : Holds p f ℓ ρ σ s)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    ∃ l τ, BufferResult p f ℓ σ ρ n a o out (Host.applyReply a.call a.initial r) r.written l τ := by
  have ready := HostLive.prepared prep
  obtain ⟨args,rfl,_⟩ := ready.arguments
  obtain ⟨g,fn,sig,_⟩ := ready.signature
  obtain ⟨low,ok⟩ := scalarGenerated fn sig accepted
  obtain ⟨i,l,ts,old,ws,after,binders,clauses,more,eqs,names,target,read,input,output,checked,
    expanded,equal,next,used,exits,goals,small⟩ :=
      bufferShape sig regular (bufferDeclared ready sig) ok
  have safe := HostLive.safe prep done
  obtain ⟨sel,known,typed',held⟩ := bufferLearned ready sig target read input output checked
    expanded low state ((HostLive.completed prep).mp done).1
  have diff := (ready.source l sel).2
  refine ⟨l,_,sel,diff,used,exits,goals,next,bufferLowNext low small equal,versionsAgree ..,
    bufferState low state ready sel known typed' safe.store safe.signed small held equal args names,
    ?_,safe.store.status,safe.store.buffer _ sel,safe.store.bufferLength,bufferWidth ..,
    bufferSlots equal diff⟩
  let t := Host.applyReply a.call a.initial r
  have keep : Agree (n+3) (assignBuffer ρ n t.status t.buf r.written)
      (withVersions ρ f n a.dst l t r.written) := .fill
  exact (keep.1 (n+2) byteSlice (by omega)).symm.trans (bufferFresh ..)

#print axioms bufferStep
end Makoto.S1.Raw.Full.HostQuestions
