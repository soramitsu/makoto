import HostPrefixBounds

/-! Read back the status and keep the entire mutated fourth slice in
    the outermost activation, including on the error branch. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive HostLive.Machine
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def budget : Raw.Budget := ⟨2,1⟩
abbrev PC := Raw.Config Raw.Block
def first : PC := ⟨Raw.start Raw.source 7 body,[],0⟩
def ret : Stmt := ⟨retKind,1,span⟩
def second := after first [ret] []
def last : PC := ⟨⟨7,[.block []],false,false⟩,[],2⟩

def written (key message domain bytes : Host.Bytes) (z : Int) : Store :=
  {locals := [encode key,encode message,encode domain,encode bytes,number z .I64]}

def updated (key message domain bytes : Host.Bytes) (z : Int) :=
  put (frame key message domain bytes budget) (written key message domain bytes z)

variable {p : Schema.Program} {f g : Func} {key message domain bytes out : Host.Bytes} {z : Int}
  {obs : Obs} {w : Effects.World} {Q : Machine.Goal Raw.Block}

private theorem returning : Plain Raw.source p [.block [ret]] := by
  change ∀ stmt next, some (ret,([] : Raw.Block)) = some (stmt,next) → _
  rintro _ _ eq
  cases eq
  rfl

private theorem read : readOperand (written key message domain bytes z) (.Copy 4) =
    some (number z .I64,written key message domain bytes z) := by
  have live : (number z .I64).live = true := by
    simp [number,Raw.Full.Value.live,Raw.Full.Value.every,filled]
  simp [readOperand,written,load,locate,resolve,Raw.Full.get,live,numberFree,guard]

theorem answer (h : Signature p f g) :
    effectAt Raw.source Calls.engine p f (updated key message domain bytes z) second.live.stack =
      .ok {data := updated key message domain bytes z,result := some (number z .I64)} := by
  change Calls.perform p (updated key message domain bytes z) retKind = _
  simp only [Calls.perform,updated,put,frame,retKind,bindOk,mustOk,reqOk,read]
  exact ⟨f,h.caller,(),rfl,_,rfl,rfl⟩

theorem finish (h : Signature p f g) (bound : bytes.length < 2^64) (ok : Ty.i64.Fits z) :
    Calls.finish p (updated key message domain bytes z) (number z .I64) = true := by
  have status : fits p false 64 f.ret (number z .I64) = true := by
    rw [h.ret]
    exact Static.hasFits rfl (statusHas _ ok)
  have slice : fits p false 64 (.Slice (.Int .U8)) (encode bytes) = true :=
    Static.hasFits rfl (encodeSlice _ _ bound)
  have live : (number z .I64).live = true := by
    simp [number,Raw.Full.Value.live,Raw.Full.Value.every,filled]
  have vacant : Calls.seen [0,1,2,3] 0 (written key message domain bytes z).locals = [] := by
    simp [written,Calls.seen,numberFree]
  change (true && (Calls.seen [0,1,2,3] 0 (written key message domain bytes z).locals).isEmpty &&
    (number z .I64).live && match p.fns[7]? with
    | some fn => fits p false 64 fn.ret (number z .I64) &&
        (Calls.intact p fn (written key message domain bytes z) 3 && true)
    | none => false) = true
  rw [vacant,live,h.caller]
  simp [status,Calls.intact,h.locals,locals,written,encodeLive,slice]

theorem returnStep (h : Signature p f g) (bound : bytes.length < 2^64) (ok : Ty.i64.Fits z)
    (typed : Calls.shape p (updated key message domain bytes z) = true) :
    WP Raw.source p f obs budget 1 second (updated key message domain bytes z) w Q ↔
    Q last (updated key message domain bytes z) w (number z .I64) :=
  wpReturn (c := second) (b := budget) (n := 0) (adv := {}) returning rfl
    (answer h) typed rfl (finish h bound ok)

end Makoto.S1.HostPrefix
