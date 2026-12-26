import GateRawCalls

/-! The live byte and the status slot survive the real scratch-local
    writes and bounds checks before another iteration. -/
namespace Makoto.S1.GateRaw
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure LoopStore (s : Store) (a : Host.State) : Prop extends Good s where
  one : GateLoop.One a
  buf : s.locals[0]? = some (encode a.buf)
  slot : available s 1 = true

variable {p : Schema.Program} {f g : Schema.Func} {sp gp : Spans}
  {s t : Store} {a b : Host.State} {i : Nat} {v : Raw.Full.Value}

theorem initialGood : Good initial := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro k v here
  have eq := List.mem_of_getElem? here
  simp [initial] at eq
  subst v
  simp [empty,Raw.Full.Value.owners,Kind.owns]

theorem setup (f : Schema.Func) :
    Raw.Full.perform f initial initKind = .ok {data := first} := by
  refine execLet f initialGood (by decide : 0 < 10) ?_ (encodeLive [0])
  have z : readOperand initial (.Const (.Int "0" .U8)) = some (number 0 .U8,initial) := by cbv
  rw [compute,z]
  simp only [must,bind,Except.bind,numberFree]
  rfl

theorem started : LoopStore first GateLoop.initial :=
  ⟨initialGood.putAt 0 (encodeOwners [0]),rfl,rfl,rfl⟩

theorem LoopStore.view (h : LoopStore s a) :
    s.locals[0]? = some (array (GateLoop.byte a.buf)) := by
  have one := h.one
  have len : a.buf.length = 1 := by
    simp [GateLoop.One,Seq.len,HostBuffers.integers] at one
    omega
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp len
  rw [h.buf,eq]
  rfl

theorem LoopStore.move (h : LoopStore s a) (far : 2 ≤ i) (free : v.owners = []) :
    LoopStore (put s i v) a := by
  refine ⟨h.toGood.putAt i free,h.one,(putNe (by omega : i ≠ 0)).trans h.buf,?_⟩
  unfold available
  rw [putNe (by omega : i ≠ 1)]
  exact h.slot

theorem LoopStore.checkedAt (h : LoopStore s a) (far : 2 ≤ i) :
    LoopStore (mark s i) a := by
  have m := h.move far (numberFree 0 .Usize)
  exact ⟨h.toGood.markAt far,h.one,m.buf,m.slot⟩

theorem LoopStore.after (h : LoopStore s a) (one : GateLoop.One b)
    (wrote : Written s 1 (some 0) a.buf b t) : LoopStore t b := by
  refine ⟨⟨wrote.length.trans h.len,?_,?_,wrote.retired.trans h.retired⟩,one,
    wrote.buffer 0 rfl,availableAfter wrote⟩
  · intro k v here
    have eq := congrArg (fun xs => xs[k]?) wrote.perLocal
    simp [here] at eq
    obtain ⟨u,slot,own⟩ := Option.map_eq_some_iff.mp eq.symm
    exact own.symm.trans (h.free k u slot)
  · unfold clear
    rw [wrote.tickets]
    exact h.clean

private theorem guarded {P : Prop} [Decidable P] {u : Unit} :
    (guard P : Option Unit) = some u ↔ P := by
  cases u
  by_cases h : P <;> simp [guard,h]

theorem LoopStore.ready (h : LoopStore s a) (decl : Shape p f g sp gp) :
    prepare p f s GateLive.kind = some (GateLive.site a.buf) := by
  have ok := prepared decl.ready
  obtain ⟨_,_,d,index,ghost,ty⟩ := priorBuffer ok (j := 0) rfl
  have one := h.one
  have len : a.buf.length = 1 := by
    simp [GateLoop.One,Seq.len,HostBuffers.integers] at one
    omega
  have loc : ByteLocal f s 0 a.buf :=
    ⟨h.buf,by rw [len]; decide,d,index,ghost,by rw [len]; exact ty⟩
  have whole := readWhole loc p
  obtain ⟨host,found,sig,fx⟩ := ok.signature
  obtain ⟨args,stmt,_,indep⟩ := ok.arguments
  cases stmt
  simp only [prepare,GateLive.kind,inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Bool.and_eq_true]
  refine ⟨host,found,.Random,HostDispatch.acceptsMetadata sig,(),sig,(),?_,(),
    ⟨ok.destination,h.slot⟩,(GateLive.site a.buf).actuals,?_,(),by rfl,
    some 0,a.buf,rfl,(),⟨indep,h.clean⟩,rfl⟩
  · simpa [List.all_eq_true] using fx
  · have literal : readArg p f s (.Value (.Const (.Int "1" .Usize))) = some (.scalar .Usize 1) := by cbv
    simp [List.mapM_cons,whole,literal,GateLive.site]

theorem Good.nothing (h : Good s) : Calls.seen [] 0 s.locals = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro pair mem
  obtain ⟨v,k⟩ := pair
  have slot : s.locals[k]? = some v := List.mk_mem_zipIdx_iff_getElem?.mp mem
  exact h.free k v slot

theorem Good.inventory (h : Good s) : s.inventory = [] := by
  rw [Store.inventory,h.retired,List.nil_append,Store.ids]
  apply List.flatMap_eq_nil_iff.mpr
  intro v mem
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp mem
  exact h.free k v slot

theorem LoopStore.finish (h : LoopStore s a) (decl : Shape p f g sp gp) :
    Calls.finish p (frame s) (number (GateLoop.byte a.buf) .U8) = true := by
  have one := h.one
  have len : a.buf.length = 1 := by
    simp [GateLoop.One,Seq.len,HostBuffers.integers] at one
    omega
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp len
  rw [eq]
  have fit : fits p false 64 (.Int .U8) (number x.val .U8) = true := by
    have := x.isLt
    simp [fits,number,Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
    omega
  change Calls.finish p (frame s) (number x.val .U8) = true
  simp [Calls.finish,frame,h.toGood.nothing,decl.main,decl.result,fit]

end Makoto.S1.GateRaw
