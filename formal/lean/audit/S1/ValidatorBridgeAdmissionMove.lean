import ValidatorBridgeAdmissionDepth

/-! A positive dynamic rule for arbitrary values, including recursively
    typed values, in a one-argument function returning its argument by
    move. Require both runtime checks at their actual 64-level limit.
    Neither the type graph nor any unused field needs unfolding. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Move
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def code (site : Nat) (sp : Span) : Block := [⟨.Return (some (.Move 0)),site,sp⟩]

structure Function (f : Func) (d : LocalDecl) (site : Nat) (sp : Span) : Prop where
  params : f.params = [⟨0,.Value⟩]
  locals : f.locals = [d]
  plain : d.ghost = false
  returns : f.ret = d.ty
  body : f.body = some (code site sp)

structure Arg (p : Schema.Program) (d : LocalDecl) (v : Value) : Prop where
  start : fits p true 64 d.ty v = true
  final : fits p false 64 d.ty v = true
  owners : v.owners.Nodup

variable {p : Schema.Program} {f : Func} {d : LocalDecl} {site i : Nat} {sp : Span} {v : Value}

def afterMove : Store := ⟨[empty],[],[]⟩
def answer (i site : Nat) (sp : Span) (v : Value) : Good :=
  ⟨⟨⟨i,[.block ⟨code site sp,1⟩],false,false⟩,[],1⟩,afterMove,v,[{}],[afterMove]⟩

theorem opened (fn : Function f d site sp) (arg : Arg p d v) :
    init p f [v] = some ⟨[v],[],[]⟩ := by
  have live := Static.hasLive (Static.fitsHas arg.final)
  simp [init,fn.params,fn.locals,slotKinds,fn.plain,live,typed,arg.start,
    Store.inventory,Store.ids,arg.owners]
  rfl

theorem moved (live : v.live = true) :
    readOperand ⟨[v],[],[]⟩ (.Move 0) = some (v,afterMove) := by
  simp [readOperand,load,locate,resolve,Full.get,live,guard,Store.replace,afterMove]

theorem ran (index : p.fns[i]? = some f) (fn : Function f d site sp) (arg : Arg p d v)
    (steps depth fuel : Nat) :
    enter p i [v] ⟨steps+1,depth+1⟩ (fuel+1) = .success (answer i site sp v) := by
  have live := Static.hasLive (Static.fitsHas arg.final)
  have found : beginAt machine p i = some ⟨start machine i (code site sp),[],0⟩ := by
    simp [beginAt,index,fn.body]
  have done : effectAt machine engine p f ⟨[v],[],[]⟩ (start machine i (code site sp)).stack =
      .ok ⟨afterMove,{},some v⟩ := by
    change perform f _ (.Return (some (.Move 0))) = _
    simp [perform,moved live,must]
    rfl
  have shape : engine.shape p f afterMove = true := by
    simp [engine,typed,fn.locals,afterMove,fits,empty]
  have endAt : engine.finish p f afterMove v = true := by
    simp [engine,Full.finish,afterMove,Store.ids,Value.owners,Kind.owns,empty,live,fn.returns,arg.final]
  simp only [enter,Nat.succ_ne_zero,if_false,index,found,opened fn arg,drive]
  have status : (step machine p ⟨steps+1,depth+1⟩ {} ⟨start machine i (code site sp),[],0⟩).status = .returned := rfl
  simp only [done,shape,endAt,status,if_true]
  rfl

theorem fromBytes {bytes : List UInt8} (read : Raw.decode bytes = some p)
    (index : p.fns[i]? = some f) (fn : Function f d site sp) (arg : Arg p d v)
    (steps depth fuel : Nat) :
    entry bytes i [v] ⟨steps+1,depth+1⟩ (fuel+1) = .success (answer i site sp v) ∧
    Ensures p i [v] ⟨steps+1,depth+1⟩ (fuel+1) (answer i site sp v) := by
  have hit : entry bytes i [v] ⟨steps+1,depth+1⟩ (fuel+1) = .success (answer i site sp v) := by
    simpa only [entry,read] using ran index fn arg steps depth fuel
  obtain ⟨q,uniqueQ,all⟩ := sound hit
  have eq : q = p := (unique read q).mp ((uniqueQ q).mpr rfl)
  exact ⟨hit,eq ▸ all⟩

#print axioms opened
#print axioms moved
#print axioms ran
#print axioms fromBytes
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Move
