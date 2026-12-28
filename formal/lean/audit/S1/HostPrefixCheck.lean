import HostPrefix

/-! From four ordinary byte slices at entry to the exact prepared host
    request. The key, message and domain are shared views. The output
    is an exclusive parameter with a complete value in its own slot. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Schema.Program} {f g : Func} {key message domain out : Host.Bytes}

theorem beginAt {C : Type} (h : Signature p f g) (cur : Raw.Cursor C) :
    Raw.beginAt cur p 7 = some ⟨Raw.start cur 7 body,[],0⟩ := by
  simp [Raw.beginAt,h.caller,h.body]

theorem boot (h : Signature p f g) (key message domain out : Host.Bytes) (b : Raw.Budget) :
    Calls.boot f 7 (store key message domain out) b = frame key message domain out b := by
  simp only [Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,h.params]
  rfl

private theorem fit (xs : Host.Bytes) (bound : xs.length < 2^64) :
    fits p true 64 (.Slice (.Int .U8)) (encode xs) = true :=
  Static.hasFits rfl (Static.widen (encodeSlice p xs bound))

theorem typed (h : Signature p f g) (ok : Legal key message domain out) :
    Raw.Full.typed p f (store key message domain out) = true := by
  unfold Raw.Full.typed
  rw [h.locals]
  change (true && (fits p true 64 _ (encode key) && (fits p true 64 _ (encode message) &&
    (fits p true 64 _ (encode domain) && (fits p true 64 _ (encode out) && true))))) = true
  rw [fit _ ok.key,fit _ ok.message,fit _ ok.domain,fit _ ok.out]
  rfl

theorem inventory (key message domain out : Host.Bytes) :
    (store key message domain out).inventory = [] := by
  have hole : empty.owners = [] := by simp [empty,Raw.Full.Value.owners,Kind.owns]
  simp [Store.inventory,Store.ids,store,values,encodeOwners,hole]

theorem entry (h : Signature p f g) (ok : Legal key message domain out) :
    Calls.prepare p f (values key message domain out) = some (store key message domain out) := by
  have shape := typed h ok
  rw [Raw.Full.typed,h.locals] at shape
  have free := inventory key message domain out
  have live : (values key message domain out).all Raw.Full.Value.live = true := by
    simp [values,encodeLive]
  have nodes : (store key message domain out).inventory.Nodup := by rw [free]; exact List.nodup_nil
  simp only [Calls.prepare,init,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq]
  rw [h.params,h.locals]
  exact ⟨(),⟨rfl,by simp [values,locals]⟩,(),rfl,(),rfl,(),live,(),
    by rw [Bool.and_eq_true]; exact ⟨shape,decide_eq_true nodes⟩,rfl⟩

theorem shaped (h : Signature p f g) (ok : Legal key message domain out) (b : Raw.Budget) :
    Calls.shape p (frame key message domain out b) = true := by
  rw [← boot h]
  exact (Calls.bootShape (g := f) h.caller).trans (typed h ok)

theorem emptyBooks (key message domain out : Host.Bytes) (b : Raw.Budget) :
    Calls.engine.books (frame key message domain out b) = [] := by
  have hole : empty.owners = [] := by simp [empty,Raw.Full.Value.owners,Kind.owns]
  simp [Engine.books,Calls.engine,Calls.State.acts,Calls.Act.ids,Calls.seen,
    frame,store,values,encodeOwners,hole]

private theorem shared {s : Store} {i : Nat} {xs : Host.Bytes} (local' : ByteLocal f s i xs) :
    readArg p f s (.Shared ⟨i,[]⟩) = some (.shared xs) := by
  have got := readWhole local' p
  simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at got
  obtain ⟨_,_,_,here,e⟩ := got
  cases e
  simp only [readArg,Option.bind_eq_bind,here,Option.bind_some]
  rfl

theorem operands (h : Signature p f g) (ok : Legal key message domain out) :
    args.mapM (readArg p f (store key message domain out)) = some (actuals key message domain out) := by
  let s := store key message domain out
  have k : ByteLocal f s 0 key := ⟨rfl,ok.key,locals[0],by rw [h.locals]; rfl,rfl,.inl rfl⟩
  have m : ByteLocal f s 1 message := ⟨rfl,ok.message,locals[1],by rw [h.locals]; rfl,rfl,.inl rfl⟩
  have d : ByteLocal f s 2 domain := ⟨rfl,ok.domain,locals[2],by rw [h.locals]; rfl,rfl,.inl rfl⟩
  have o : ByteLocal f s 3 out := ⟨rfl,ok.out,locals[3],by rw [h.locals]; rfl,rfl,.inl rfl⟩
  have scalar : readArg p f s (.Value (.Const (.Int "3" .Usize))) = some (.scalar .Usize 3) := by cbv
  have lit : readArg p f s (.Const 2) = some (.shared aug) := by
    simp only [readArg,Option.bind_eq_bind,h.literal,Option.bind_some]
    rfl
  change args.mapM (readArg p f s) = _
  simp only [args,List.mapM_cons,shared k,shared m,scalar,shared d,lit,readWhole o p]
  rfl

theorem prepared (h : Signature p f g) (ok : Legal key message domain out) :
    HostLive.prepare p f (store key message domain out) kind = some (site key message domain out) := by
  have metadata := HostDispatch.acceptsMetadata h.builtin
  have noFx : g.effects = [] := (HostSignatures.exactSignature h.builtin).2.1
  have valid : resultSlot f 4 = true := by rw [resultSlot,h.locals,h.params]; rfl
  have separate : independent f args 4 (some 3) = true := by
    simp only [independent,mutableRoot,h.locals,h.params]
    rfl
  have output : selectOutput (actuals key message domain out) = some (some 3,out) := rfl
  simp only [HostLive.prepare,kind,inspect,Option.bind_eq_bind,h.callee,Option.bind_some,
    metadata,h.builtin,noFx,valid,operands h ok,output,separate]
  rfl

theorem checked (h : Signature p f g) (ok : Legal key message domain out) (b : Raw.Budget) :
    Machine.check p (frame key message domain out b) kind = some (f,site key message domain out) := by
  simp only [Machine.check,frame,Option.bind_eq_bind,h.caller,Option.bind_some,prepared h ok]
  rfl

#print axioms beginAt
#print axioms entry
#print axioms boot
#print axioms shaped
#print axioms emptyBooks
#print axioms operands
#print axioms prepared
#print axioms checked
end Makoto.S1.HostPrefix
