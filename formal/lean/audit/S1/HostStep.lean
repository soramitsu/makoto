import HostWriteTyped
import HostRequest

/-! A checked transition from an actual Core store. The input is one
    proposed host reply. A mismatched declaration, unavailable operand,
    invalid loan or reply outside the contract leaves the transition
    undefined. The logical rule quantifies over integer-list witnesses,
    independently of any procedure for producing a reply. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

def prepare (p : Schema.Program) (f : Func) (s : Raw.Full.Store) (k : StmtKind) : Option Site :=
  inspect p f s (readArg p f s) k

def Site.initial (a : Site) : Host.State := ⟨0,a.old⟩
def Site.call (a : Site) : Host.Call Inputs := request a.op a.actuals

private instance (n m : Nat) (z : Int) (shape : Host.Range) :
    Decidable (Host.success n m z shape) := by
  cases shape <;> unfold Host.success <;> infer_instance

private instance (obs : Host.Observe Inputs) (c : Host.Call Inputs) (s : Host.State) (r : Host.Reply) :
    Decidable (Host.Admitted obs c s r) := by
  unfold Host.Admitted Host.rangeOK
  dsimp only
  split <;> infer_instance

def finish (obs : Host.Observe Inputs) (s : Raw.Full.Store) (w : Effects.World)
    (a : Site) (r : Host.Reply) : Option (Raw.Full.Store × Effects.World) :=
  if Host.Admitted obs a.call a.initial r then
    some (write s a.dst a.slot (Host.applyReply a.call a.initial r), Host.charge a.call.op w)
  else none

def step (p : Schema.Program) (f : Func) (k : StmtKind) (obs : Host.Observe Inputs)
    (s : Raw.Full.Store) (w : Effects.World) (r : Host.Reply) :=
  (prepare p f s k).bind fun a => finish obs s w a r

variable {p : Schema.Program} {f : Func} {k : StmtKind} {obs : Host.Observe Inputs}
  {a : Site} {s out : Raw.Full.Store} {w u : Effects.World} {r : Host.Reply} {t : Host.State}

theorem prepared (ok : prepare p f s k = some a) :
    Ready p f s k (readArg p f s) a :=
  inspectReady (fun h => readBuffer h) ok

theorem completed (ok : prepare p f s k = some a) :
    step p f k obs s w r = some (out,u) ↔
      Host.Admitted obs a.call a.initial r ∧
      out = write s a.dst a.slot (Host.applyReply a.call a.initial r) ∧
      u = Host.charge a.call.op w := by
  simp only [step,ok,Option.bind_some,finish]
  split
  · simp_all [eq_comm]
  · simp_all

/-- There is a possible next store for every prepared call. This says
    nothing about when an external provider completes the operation. -/
theorem progress (ok : prepare p f s k = some a) (obs : Host.Observe Inputs) (w : Effects.World) :
    ∃ r out u, step p f k obs s w r = some (out,u) := by
  obtain ⟨r,permitted⟩ := Host.permitted obs a.call a.initial
  exact ⟨r,_,_,(completed ok).mpr ⟨permitted,rfl,rfl⟩⟩

/-- The abstract caller postcondition. Use the ordinary checked list of
    local updates. The fresh write window in Outcome is existential. -/
def Post (obs : Host.Observe Inputs) (a : Site) (s : Raw.Full.Store) (w : Effects.World)
    (out : Raw.Full.Store) (u : Effects.World) : Prop :=
  u = HostDispatch.charged a.op w ∧
  ∃ t : Host.State, HostDispatch.Outcome obs a.op (start a.op a.actuals)
    (count a.op a.actuals) (inputs a.op a.actuals) a.initial t ∧
    replace s a.dst a.slot t = some out

private theorem replaced (ok : prepare p f s k = some a) (t : Host.State) :
    replace s a.dst a.slot t = some (write s a.dst a.slot t) :=
  write_replace (prepared ok).vacant (prepared ok).source (prepared ok).tickets

/-- Both directions use the identical operations on the actual argument
    tuple, the initial bytes and the caller's effect history. -/
theorem exactStep (ok : prepare p f s k = some a) :
    (∃ reply, step p f k obs s w reply = some (out,u)) ↔ Post obs a s w out u := by
  constructor
  · rintro ⟨reply,ran⟩
    obtain ⟨admitted,rfl,rfl⟩ := (completed ok).mp ran
    have invoked : (Host.invoke obs a.call).run (a.initial,w)
        (.ok (Host.applyReply a.call a.initial reply,Host.charge a.call.op w)) :=
      ⟨reply,admitted,rfl⟩
    obtain ⟨facts,charge⟩ := HostDispatch.exactInvocation.mp invoked
    exact ⟨charge,_,facts,replaced ok _⟩
  · rintro ⟨charge,t,facts,updated⟩
    have invoked : (Host.invoke obs a.call).run (a.initial,w) (.ok (t,u)) :=
      HostDispatch.exactInvocation.mpr ⟨facts,charge⟩
    obtain ⟨reply,admitted,eq⟩ := invoked
    cases eq
    rw [replaced ok] at updated
    exact ⟨reply,(completed ok).mpr ⟨admitted,(Option.some.inj updated).symm,rfl⟩⟩

structure Safe (p : Schema.Program) (f : Func) (a : Site) (s : Raw.Full.Store)
    (w : Effects.World) (out : Raw.Full.Store) (u : Effects.World) (t : Host.State) : Prop where
  store : Written s a.dst a.slot a.old t out
  typed : Raw.Full.typed p f s = true → Raw.Full.typed p f out = true
  effect : ∃ g, p.fns[a.callee]? = some g ∧ HostSignatures.accepts a.op g = true ∧
    (∀ e ∈ g.effects, e ∈ f.effects) ∧ u = {w with history := w.history ++ g.effects.map HostDispatch.lower}
  signed : -9223372036854775808 ≤ t.status ∧ t.status ≤ 9223372036854775807
  frame : ∀ i : Nat, (i : Int) < (Host.bounds a.call a.initial).1 ∨
      (Host.bounds a.call a.initial).2 ≤ i → t.buf[i]? = a.old[i]?

theorem safe (ok : prepare p f s k = some a)
    (ran : step p f k obs s w r = some (out,u)) :
    Safe p f a s w out u (Host.applyReply a.call a.initial r) := by
  obtain ⟨accepted,rfl,rfl⟩ := (completed ok).mp ran
  have checked := prepared ok
  have fr := Host.frame accepted
  have wrote := write_ok checked.vacant checked.source fr.1 accepted.1.1
  obtain ⟨g,index,decl,grants⟩ := checked.signature
  have invoked : (Host.invoke obs a.call).run (a.initial,w)
      (.ok (Host.applyReply a.call a.initial r,Host.charge a.call.op w)) :=
    ⟨r,accepted,rfl⟩
  obtain ⟨_,_,_,bounds,charge,_⟩ := HostDispatch.declared decl invoked
  exact ⟨wrote,typedAfter checked wrote,⟨g,index,decl,grants,charge⟩,bounds,fr.2⟩

/-- Universal obligations over the logical postcondition are sufficient
    and necessary for every possible accepted completion. -/
theorem wp (ok : prepare p f s k = some a) (Q : Raw.Full.Store → Effects.World → Prop) :
    (∀ out u, Post obs a s w out u → Q out u) ↔
    (∀ reply out u, step p f k obs s w reply = some (out,u) → Q out u) := by
  constructor
  · exact fun valid reply out u ran => valid out u ((exactStep ok).mp ⟨reply,ran⟩)
  · intro all out u post
    obtain ⟨reply,ran⟩ := (exactStep ok).mpr post
    exact all reply out u ran

#print axioms progress
#print axioms exactStep
#print axioms safe
#print axioms wp
end Makoto.S1.HostLive
