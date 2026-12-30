import HostMixedDeclaration

/-! Relate the mixed dispatcher to the exact outcome of the allocating engine.
    A constructor boundary explains the engine's invalid result at a specific
    site and tick. It is covered by the scheduler contract, never by a
    successful ordinary run. A resource refusal is allowed only in safety. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

abbrev Property := {obs : Machine.Obs} → Schema.Program → HostBox.Request obs →
  Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value → Prop

def Realizes (R : Property) : Prop :=
  ∀ {obs : Machine.Obs} {p : Schema.Program} {req : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value},
    HostReserve.enter p req = .success out → R p req out

variable {obs : Machine.Obs} {bs : List UInt8} {p : Schema.Program} {f : Func}
    {a : HostBox.Request obs} {rest : Driver obs} {allow : Bool} {R : Property}

def Refused (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs) : Prop :=
  ∃ site ticks, Dispatch.read bs a = .ordinary (.rejected .limit site ticks) ∧
    HostReserve.enter p a = .rejected .limit site ticks ∧
    HostReserve.entry bs a = .rejected .limit site ticks

variable [Meaning]

def Completed (R : Property) (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) : Prop :=
  ∃ out, Dispatch.read bs a = .ordinary (.success out) ∧
    HostReserve.enter p a = .success out ∧ HostReserve.entry bs a = .success out ∧
    R p a out ∧ Dispatch.Rules.Restored p f a out ∧
    Promises p f a.args out.memory.host.calls.live.store out.value

def Transferred (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (f : Func) (rest : Driver obs) (allow : Bool) : Prop :=
  ∃ q, Dispatch.read bs a = .handoff q ∧ Entry.enter p a = some q ∧
    HostReserve.enter p a = .rejected .invalid
      (Raw.Full.place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks + 1) ∧
    Service.Correct p a f rest (.handoff q) ∧
    (allow = false → ∃ rates, Dispatch.Rules.Complete p a f rest rates (.handoff q))

def Decision (R : Property) (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) (rest : Driver obs) (allow : Bool) : Prop :=
  Completed R bs p a f ∨ Transferred bs p a f rest allow ∨
    (allow = true ∧ Refused bs p a)

omit [Meaning] in
theorem zero (dec : Raw.decodeAll bs = some p) (empty : a.budget.depth = 0) :
    Refused bs p a := by
  refine ⟨0,0,?_⟩
  simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.start,HostReserve.entry,
    HostReserve.enter,empty,if_true,and_self]

theorem decide (runs : Realizes R) (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (ok : Coverage.Result p a f rest allow (Dispatch.read bs a)) :
    Decision R bs p a f rest allow := by
  have dec : Raw.decodeAll bs = some p := by
    cases read : Raw.decodeAll bs with
    | none =>
      simp only [Dispatch.read,EchoLock.decodeExact,read,Coverage.Result] at ok
      cases ok.1
    | some q =>
      have eq := (same q).mp (Raw.represents read)
      exact congrArg some eq
  have read : Dispatch.read bs a = Dispatch.start p a := by
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
  cases hit : Dispatch.read bs a with
  | ordinary answer =>
    have run := (Dispatch.ordinary.mp (read.symm.trans hit)).2
    rw [hit] at ok
    cases answer with
    | rejected why site ticks =>
      obtain ⟨rfl,rfl⟩ := ok
      refine .inr (.inr ⟨rfl,site,ticks,hit,run,?_⟩)
      rw [HostReserve.entry,dec]
      exact run
    | success out =>
      refine .inl ⟨out,hit,run,?_,runs run,ok.1⟩
      rw [HostReserve.entry,dec]
      exact run
  | handoff q =>
    rw [hit] at ok
    obtain ⟨g,c,t,h⟩ := Dispatch.handoff.mp (read.symm.trans hit)
    exact .inr (.inl ⟨q,hit,open_iff.mpr ⟨g,c,t,h⟩,h.issued.2.2,ok⟩)

#print axioms zero
#print axioms decide
end Makoto.S1.Cooperative.Network.Typed.Mixed
