import EchoCloseLocal

/-! Execute the scalar portion of the worker suffix. The incoming atomic
    word will be taken from the scheduler's selected cell. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive EchoCounter
open Full hiding word
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f : Func} {s : Store} {socket parent old : Int}
  {obs : Host.Observe Inputs} {r : Host.Reply} {w : Effects.World}

theorem testStep (f : Func) (found : s.locals[3]? = some (word parent))
    (free : writable s 37) :
    Calls.inside f s test = .ok {data := put s 37 (bit (decide (parent ≠ 0)))} := by
  let flag := bit (decide (parent ≠ 0))
  have const : readOperand s (.Const (.Int "0" .U64)) = some (word 0,s) := by
    have literal : Full.constant (.Int "0" .U64) = some (word 0) := by cbv
    simp [readOperand,literal]
  have eval : Full.binary .Ne (word parent) (word 0) = .ok flag := by
    simp [flag,Full.binary,word,number,Value.owners,Kind.owns,kin,require,same,sameAll]
    rfl
  have done : compute s (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64))) = .ok (flag,s) := by
    simp only [compute,copied found (wordLive _) (wordFree _),must,bind,Except.bind,const,eval]
    rfl
  have set : Full.assign s ⟨37,[]⟩ flag = some (put s 37 flag) :=
    (installed free (bitLive _)).1
  change perform f s (.Let 37 (.Binary .Ne (.Copy 3) (.Const (.Int "0" .U64)))) = _
  rw [perform,done]
  change (do return {data := ← must (Full.assign s ⟨37,[]⟩ flag)} : X Change) = _
  rw [set]
  rfl

def ValidReply (obs : Host.Observe Inputs) (socket : Int) (r : Host.Reply) :=
  Host.Admitted obs (net socket).call (net socket).initial r

def closed (s : Store) (status : Int) : Store :=
  {s with locals := s.locals.set 33 (number status .I64)}

def charged (w : Effects.World) := {w with history := w.history ++ [Effect.net]}

def saved (s : Store) (status : Int) :=
  put (closed s status) 34 (number status .I64)
def fetched (s : Store) (status old : Int) :=
  put (saved s status) 35 (word old)
def kept (s : Store) (status old : Int) :=
  put (fetched s status old) 36 (word old)
def last (s : Store) (status old parent : Int) :=
  put (kept s status old) 37 (bit (decide (parent ≠ 0)))

structure Done (p : Schema.Program) (f : Func) (s : Store) (w : Effects.World)
    (obs : Host.Observe Inputs) (r : Host.Reply) (parent old : Int) : Prop where
  actual : HostLive.step p f close obs s w r = some (closed s r.status,charged w)
  local33 : typed p f (closed s r.status) = true
  copyClose : Calls.inside f (closed s r.status) (keep 33 34) = .ok {data := saved s r.status}
  local34 : typed p f (saved s r.status) = true
  storeOld : Full.assign (saved s r.status) ⟨35,[]⟩ (word old) = some (fetched s r.status old)
  local35 : typed p f (fetched s r.status old) = true
  copyOld : Calls.inside f (fetched s r.status old) (keep 35 36) = .ok {data := kept s r.status old}
  local36 : typed p f (kept s r.status old) = true
  compare : Calls.inside f (kept s r.status old) test = .ok {data := last s r.status old parent}
  local37 : typed p f (last s r.status old parent) = true
  condition : branch (last s r.status old parent) (.Copy 37) =
    .ok {data := last s r.status old parent, advice := {condition := decide (parent ≠ 0)}}
  supplied : readOperand (last s r.status old parent) (.Copy 3) =
    some (word parent,last s r.status old parent)
  result : Calls.inside f (last s r.status old parent) (.Return none) =
    .ok {data := last s r.status old parent,result := some Full.unit}
  roots : ∀ i ∈ FixedSlots.roots f, Calls.Same i s (closed s r.status)
  other : ∀ j, j < 33 → (last s r.status old parent).locals[j]? = s.locals[j]?

theorem progress (ok : layout p f = true) (start : Start p f s socket parent) :
    ∃ r, ValidReply obs socket r ∧ ∃ t u, HostLive.step p f close obs s w r = some (t,u) := by
  obtain ⟨r,t,u,step⟩ := HostLive.progress (prepared ok start) obs w
  exact ⟨r,((completed (prepared ok start)).mp step).1,t,u,step⟩

theorem steps (ok : layout p f = true) (start : Start p f s socket parent)
    (valid : ValidReply obs socket r) (range : Data.inRange .U64 old = true) :
    Done p f s w obs r parent old := by
  have prep := prepared ok start
  have step : HostLive.step p f close obs s w r = some (closed s r.status,charged w) :=
    (completed prep).mpr ⟨valid,rfl,rfl⟩
  have safe := HostLive.safe prep step
  have at33 : (closed s r.status).locals[33]? = some (number r.status .I64) := safe.store.status
  have live : (number r.status .I64).live = true := safe.store.statusLive
  have free34 : writable (closed s r.status) 34 := by
    simpa [writable,closed] using start.free 34 (by decide) (by decide)
  have free35 : writable (saved s r.status) 35 := by
    simpa [writable,saved,put,closed] using start.free 35 (by decide) (by decide)
  have free36 : writable (fetched s r.status old) 36 := by
    simpa [writable,fetched,saved,put,closed] using start.free 36 (by decide) (by decide)
  have free37 : writable (kept s r.status old) 37 := by
    simpa [writable,kept,fetched,saved,put,closed] using start.free 37 (by decide) (by decide)
  have fit33 := safe.typed start.good
  have fit34 : typed p f (saved s r.status) = true :=
    typedPut fit33 ok (i := 34) (ty := .Int .I64) (by decide)
      (Static.hasFits (by rfl) (Static.widen (safe.store.statusHas p)))
  have good : fits p true 64 (.Int .U64) (word old) = true :=
    Static.hasFits (by rfl) (.number range)
  have fit35 : typed p f (fetched s r.status old) = true :=
    typedPut fit34 ok (i := 35) (by decide) good
  have fit36 : typed p f (kept s r.status old) = true :=
    typedPut fit35 ok (i := 36) (by decide) good
  have fit37 : typed p f (last s r.status old parent) = true :=
    typedPut fit36 ok (i := 37) (ty := .Bool) (by decide) (Static.hasFits (by rfl) .bit)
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
  refine ⟨step,fit33,stored f free34 at33 live (by simp [number,Value.owners,Kind.owns]),fit34,
    (installed free35 (wordLive _)).1,fit35,stored f free36 at35 (wordLive _) (wordFree _),fit36,
    testStep f at3 free37,fit37,?_,copied ((other 3 (by decide)).trans start.parentAt)
      (wordLive _) (wordFree _),rfl,fun _ yes => FixedSlots.hostSame stable step yes,other⟩
  rw [branch,copied at37 (bitLive _) (bitFree _)]
  rfl

#print axioms steps
end Makoto.S1.EchoClose
