import HostMixedReaderDepth

/-! Verify the four locals used by the two environment calls and
    their copies. Ordinary assignments leave the caller's integer
    values live and its fresh tickets empty. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

def slotTypes (f : Schema.Func) : Bool :=
  match f.locals with
  | a::b::c::d::_ => decide (a.ty = .Int .U16 ∧ b.ty = .Int .U16 ∧
      c.ty = .Int .U64 ∧ d.ty = .Int .U64)
  | _ => false

def slots (f : Schema.Func) := decide (30 < f.locals.length) && slotTypes f

def before (r : Sample obs) := (receive r.frame r.answer).live.store
def port (r : Sample obs) := EchoReceive.put (before r) 1 r.answer.value

def result (r : Sample obs) (out : Machine.Nest.AnswerOf Raw.Window obs) :=
  let dest := EchoReceive.put (port r) 2 out.value
  {dest with retired := out.memory.calls.live.store.retired ++ dest.retired}

def pair (r : Sample obs) (out : Machine.Nest.AnswerOf Raw.Window obs) :=
  EchoReceive.put (result r out) 3 out.value

theorem clean (h : Ran p req r) (ok : slots r.parent = true) :
    EchoParent.Clean (before r) ∧ (before r).locals[0]? = some r.answer.value := by
  have width : 30 < r.frame.locals.length := by
    rw [prepared h.shape.ready]
    simpa [fresh] using of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  let t : Store := ⟨r.frame.locals,r.answer.memory.calls.live.store.retired ++ r.frame.retired,[]⟩
  have emptyFrame : EchoParent.Clean t := by
    refine ⟨⟨Nat.lt_trans (by decide : 16 < 30) width,?_⟩,width,rfl⟩
    intro i v eq
    have mem : v ∈ r.frame.locals := List.mem_of_getElem? eq
    rw [prepared h.shape.ready] at mem
    simp only [fresh,List.mem_replicate] at mem
    simp [mem.2,empty,Raw.Full.Value.owners,Kind.owns]
  have free : r.answer.value.owners = [] := by
    obtain ⟨x,val,_⟩ := h.word
    rw [val]
    exact EchoReceive.numberFree ..
  exact ⟨emptyFrame.write 0 free,emptyFrame.atSlot (by decide) _⟩

theorem typedSlots (h : Ran p req r) (ok : slots r.parent = true)
    (word : IntegerEntry.integer .U64 out.value) :
    typed p r.parent (port r) = true ∧ typed p r.parent (result r out) = true ∧
    typed p r.parent (pair r out) = true := by
  have frame := prepared h.shape.ready
  have typedInit := h.shape.outer
  have decl := (Bool.and_eq_true_iff.mp ok).2
  unfold slotTypes at decl
  split at decl <;> try contradiction
  rename_i a b c d rest locals
  obtain ⟨aTy,bTy,cTy,dTy⟩ := of_decide_eq_true decl
  obtain ⟨x,xEq,xFit⟩ := h.word
  obtain ⟨y,yEq,yFit⟩ := word
  have int16 : Raw.Full.fits p true 64 (.Int .U16) r.answer.value = true := by
    rw [xEq]
    exact xFit
  have int64 : Raw.Full.fits p true 64 (.Int .U64) out.value = true := by
    rw [yEq]
    exact yFit
  simp only [typed,port,result,pair,before,receive,put,EchoReceive.put,frame,fresh,locals,
    List.length_cons,List.replicate_succ,List.set_cons_zero,List.set_cons_succ,
    List.zip_cons_cons,List.all_cons,Bool.and_eq_true,aTy,bTy,cTy,dTy] at typedInit ⊢
  obtain ⟨len,_,_,third,fourth,tail⟩ := typedInit
  exact ⟨⟨len,int16,int16,third,fourth,tail⟩,⟨len,int16,int16,int64,fourth,tail⟩,
    ⟨len,int16,int16,int64,int64,tail⟩⟩

theorem readyPort (h : Ran p req r) (ok : slots r.parent = true) :
    EchoParent.Clean (port r) := by
  apply (clean h ok).1.write 1
  obtain ⟨x,eq,_⟩ := h.word
  rw [eq]
  exact EchoReceive.numberFree ..

theorem readyLimit (h : Ran p req r) (ok : slots r.parent = true)
    (word : IntegerEntry.integer .U64 out.value) :
    EchoParent.Clean (result r out) ∧ (result r out).locals[2]? = some out.value := by
  have valid := readyPort h ok
  have free : out.value.owners = [] := by
    obtain ⟨x,eq,_⟩ := word
    rw [eq]
    exact EchoReceive.numberFree ..
  have filled := valid.write 2 free
  exact ⟨⟨⟨filled.width,filled.owners⟩,filled.inside,filled.tickets⟩,valid.atSlot (by decide) _⟩

#print axioms clean
#print axioms typedSlots
#print axioms readyPort
#print axioms readyLimit
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
