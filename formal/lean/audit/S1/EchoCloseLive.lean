import EchoExitLock

/-! A live-slot entry point for the worker suffix. Only the socket,
    waiter, writable temporaries and absence of outstanding ownership
    matter here. No type judgment about a stale frame temporary is used. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive EchoCounter
open Full hiding word
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

structure Live (s : Store) (socket parent : Int) : Prop where
  socketAt : s.locals[0]? = some (number socket .I64)
  signed : Data.inRange .I64 socket = true
  parentAt : s.locals[3]? = some (word parent)
  open33 : available s 33 = true
  tickets : clear s 33 none = true
  capacity : 37 < s.locals.length
  free : Free s

variable {p : Schema.Program} {f : Func} {s : Store} {socket parent old : Int}
  {obs : Host.Observe Inputs} {r : Host.Reply} {w : Effects.World}

theorem Live.vacant (h : Live s socket parent) (i : Nat) (bound : i ≤ 37) :
    EchoCounter.writable s i := by
  have found := List.getElem?_eq_getElem (Nat.lt_of_le_of_lt bound h.capacity)
  exact ⟨_,found,h.free i _ found⟩

theorem Live.prepared (start : Live s socket parent) (ok : layout p f = true) :
    prepare p f s close = some (net socket) := by
  obtain ⟨d,decl,ghost,ty⟩ := field ok (i := 0) (ty := .Int .I64) (by decide)
  have localType : Goal.EchoReceive.localType f 0 (.Int .I64) = true := by
    simp [Goal.EchoReceive.localType,decl,ghost,ty]
  have read := Goal.EchoReceive.readWord localType start.socketAt start.signed p
  simp only [layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,dst⟩,_⟩,g,idx,⟨kind,signature⟩,grants⟩ := ok
  simp only [prepare,inspect,close,idx,Option.bind_eq_bind,Option.bind_some,kind,
    signature,grants,dst,start.open33,List.mapM_cons,read,List.mapM_nil]
  simp [selectOutput,Actual.output,start.tickets,guard]
  rfl

structure LiveDone (p : Schema.Program) (f : Func) (s : Store) (w : Effects.World)
    (obs : Host.Observe Inputs) (r : Host.Reply) (parent old : Int) : Prop where
  actual : HostLive.step p f close obs s w r = some (closed s r.status,charged w)
  copyClose : Calls.inside f (closed s r.status) (keep 33 34) = .ok {data := saved s r.status}
  storeOld : Full.assign (saved s r.status) ⟨35,[]⟩ (word old) = some (fetched s r.status old)
  copyOld : Calls.inside f (fetched s r.status old) (keep 35 36) = .ok {data := kept s r.status old}
  compare : Calls.inside f (kept s r.status old) test = .ok {data := last s r.status old parent}
  condition : branch (last s r.status old parent) (.Copy 37) =
    .ok {data := last s r.status old parent, advice := {condition := decide (parent ≠ 0)}}
  supplied : readOperand (last s r.status old parent) (.Copy 3) =
    some (word parent,last s r.status old parent)
  result : Calls.inside f (last s r.status old parent) (.Return none) =
    .ok {data := last s r.status old parent,result := some Full.unit}
  roots : ∀ i ∈ FixedSlots.roots f, Calls.Same i s (closed s r.status)
  other : ∀ j, j < 33 → (last s r.status old parent).locals[j]? = s.locals[j]?
  closedAt : (last s r.status old parent).locals[34]? = some (number r.status .I64)
  oldAt : (last s r.status old parent).locals[36]? = some (word old)
  validStatus : Data.inRange .I64 r.status = true
  validOld : Data.inRange .U64 old = true

theorem Live.steps (start : Live s socket parent) (ok : layout p f = true)
    (valid : ValidReply obs socket r) (range : Data.inRange .U64 old = true) :
    LiveDone p f s w obs r parent old := by
  have prep := start.prepared ok
  have step : HostLive.step p f close obs s w r = some (closed s r.status,charged w) :=
    (completed prep).mpr ⟨valid,rfl,rfl⟩
  have safe := HostLive.safe prep step
  have at33 : (closed s r.status).locals[33]? = some (number r.status .I64) := safe.store.status
  have live : (number r.status .I64).live = true := safe.store.statusLive
  have free34 : writable (closed s r.status) 34 := by
    simpa [writable,closed] using start.vacant 34 (by decide)
  have free35 : writable (saved s r.status) 35 := by
    simpa [writable,saved,put,closed] using start.vacant 35 (by decide)
  have free36 : writable (fetched s r.status old) 36 := by
    simpa [writable,fetched,saved,put,closed] using start.vacant 36 (by decide)
  have free37 : writable (kept s r.status old) 37 := by
    simpa [writable,kept,fetched,saved,put,closed] using start.vacant 37 (by decide)
  have other : ∀ j, j < 33 → (last s r.status old parent).locals[j]? = s.locals[j]? := by
    intro j small
    simp [last,kept,fetched,saved,put,closed,show 33 ≠ j by omega,show 34 ≠ j by omega,
      show 35 ≠ j by omega,show 36 ≠ j by omega,show 37 ≠ j by omega]
  have at3 : (kept s r.status old).locals[3]? = some (word parent) := by
    simpa [kept,fetched,saved,put,closed] using start.parentAt
  have at35 : (fetched s r.status old).locals[35]? = some (word old) :=
    (installed free35 (wordLive _)).2.1
  have at37 : (last s r.status old parent).locals[37]? = some (bit (decide (parent ≠ 0))) :=
    (installed free37 (bitLive _)).2.1
  have stable := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨step,stored f free34 at33 live (Goal.EchoReceive.numberFree ..),
    (installed free35 (wordLive _)).1,stored f free36 at35 (wordLive _) (wordFree _),
    testStep f at3 free37,?_,copied ((other 3 (by decide)).trans start.parentAt)
      (wordLive _) (wordFree _),rfl,fun _ yes => FixedSlots.hostSame stable step yes,other,?_,?_,?_,range⟩
  · rw [branch,copied at37 (bitLive _) (bitFree _)]
    rfl
  · simpa [last,kept,fetched,put,saved] using (installed free34 live).2.1
  · simpa [last,kept,put] using (installed free36 (wordLive old)).2.1
  · have fit : fits p true 64 (.Int .I64) (number r.status .I64) = true :=
      Static.hasFits (by rfl) (Static.widen (safe.store.statusHas p))
    simpa [number,fits] using fit

#print axioms Live.prepared
#print axioms Live.steps
end Makoto.S1.EchoClose
