import EchoHandoffPreserve

/-! Execute the two per-read initializers after a positive receive. -/

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive HostBuffers
open EchoReceive (Free InputsOK put putOther Caller Trace)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {p : Schema.Program} {f : Func} {m : Calls.State} {s t : Store}
  {u n i : Nat} {fd : Int} {bs : Host.Bytes} {r : Host.Reply}
  {obs : Machine.Obs} {w w' : Effects.World} {rs rs' : Machine.Tape obs}

def stopped : Schema.Rvalue := .Use (.Const (.Bool false))

def ops : List (Nat × StmtKind × Advice) :=
  [(20,.Let 17 (EchoStart.zero .U64),{}),(21,.Let 18 stopped,{})]

def initial (t : Store) := put (put t 17 (number 0 .U64)) 18 (bit false)

def received (fd : Int) (bs : Host.Bytes) (u : Nat) (r : Host.Reply) : List Int :=
  integers (EchoReceive.output fd bs u r).buf

structure Opened (s t : Store) (fd : Int) (bs : Host.Bytes) (u n : Nat) (r : Host.Reply) : Prop where
  start : EchoFrameCall.Start t fd (received fd bs u r) (u + r.status.toNat) 0
  window : EchoReceive.Received (integers bs) u r (received fd bs u r)
  positive : 0 < r.status
  fresh : u < u + r.status.toNat
  rounds : t.locals[6]? = some (number n .U64)
  bound : n ≤ 1000000
  got : t.locals[16]? = some (number r.status.toNat .U64)
  width : t.locals.length = s.locals.length
  args : ∀ i, i < 4 → t.locals[i]? = s.locals[i]?

theorem initialSteps (who : Caller p f m) (ok : EchoFrameCall.Clear t) :
    Trace p ops ⟨Machine.put m t,w,rs⟩ ⟨Machine.put m (initial t),w,rs⟩ ∧
    EchoFrameCall.Clear (initial t) ∧
    (initial t).locals[17]? = some (number 0 .U64) ∧
    (initial t).locals[18]? = some (bit false) := by
  have prev : compute t (EchoStart.zero .U64) = .ok (number 0 .U64,t) := by
    have c : readOperand t (.Const (.Int "0" .U64)) = some (number 0 .U64,t) := by cbv
    rw [EchoStart.zero,compute,c]
    rfl
  let a := put t 17 (number 0 .U64)
  have flag : compute a stopped = .ok (bit false,a) := by
    have c : readOperand a (.Const (.Bool false)) = some (bit false,a) := by cbv
    rw [stopped,compute,c]
    rfl
  have last : EchoFrameCall.Clear a := ok.put 17 (EchoReceive.numberFree ..)
  exact ⟨.step (EchoFrameCall.Clear.localStep ok who (by decide : 17 ≤ 32) prev
      (EchoReceive.numberLive ..)) (.step (EchoFrameCall.Clear.localStep last who
        (by decide : 18 ≤ 32) flag (EchoReceive.bitLive ..)) (.done _)),
    last.put 18 (EchoReceive.bitFree ..),
    (putOther (by decide : 18 ≠ 17)).trans (EchoWriteback.atSlot ok (by decide) _),
    EchoWriteback.atSlot last (by decide) _⟩

theorem same (low : i < 17) : (initial t).locals[i]? = t.locals[i]? :=
  (putOther (by omega : 18 ≠ i)).trans (putOther (by omega : 17 ≠ i))

theorem positive {next : Span} (who : Caller p f m) (input : EchoStart.Round s fd bs u n)
    (wide : 32 < s.locals.length)
    (trace : Trace p (EchoReceive.path next false) ⟨Machine.put m s,w,rs⟩
      ⟨Machine.put m t,w',rs'⟩) (res : EchoReceive.Result fd bs u r t)
    (yes : 0 < r.status) :
    Trace p ops ⟨Machine.put m t,w',rs'⟩ ⟨Machine.put m (initial t),w',rs'⟩ ∧
    Opened s (initial t) fd bs u n r := by
  have h0 : Calls.Same 0 s t := receiveFrame who.types trace (by decide) (by decide) (by decide)
  have h6 : Calls.Same 6 s t := receiveFrame who.types trace (by decide) (by decide) (by decide)
  have clear : EchoFrameCall.Clear t := ⟨res.free,by rw [h0.1]; exact wide⟩
  obtain ⟨steps,free,prev,flag⟩ := initialSteps (w := w') (rs := rs') who clear
  have array : t.locals[4]? = some (EchoParse.input (received fd bs u r)) := by
    simpa only [received,EchoParse.input,integers,List.map_map,Function.comp_def,HostLive.encode]
      using res.array
  refine ⟨steps,⟨⟨free,(same (by decide)).trans (h0.2.trans input.socket),
    (same (by decide)).trans array,(same (by decide)).trans res.used,prev,flag,
    res.window.ready,res.window.ready.fits⟩,res.window,yes,by omega,
    (same (by decide)).trans (h6.2.trans input.rounds),input.bound,
    (same (by decide)).trans (res.got yes),?_,?_⟩⟩
  · simpa [initial,put] using h0.1
  · intro j lt
    have h : Calls.Same j s t := receiveFrame who.types trace (by omega) (by omega) (by omega)
    exact (same (by omega)).trans h.2

#print axioms positive
end Makoto.S1.Raw.Full.Goal.EchoHandoff
