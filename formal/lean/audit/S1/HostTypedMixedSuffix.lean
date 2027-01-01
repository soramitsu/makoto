import HostTypedMixedTable
import HostMixedProgress

/-! Factor the continuation driver out of the execution judgment. Only a
    transfer reached by an admissible request can consult that driver. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.Startup
open HostReserve.VC (actual)

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

structure Switch {obs : Machine.Obs} [Meaning] (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) (q : Node obs) : Prop where
  index : p.fns[a.fid]? = some f
  body : ∃ code, f.body = some code
  typed : Static.Admissible p f a.args
  requires : Requires p f a.args
  reached : Dispatch.read bs a = .handoff q

def Services (bs : List UInt8) (p : Schema.Program) : Prop :=
  ∀ m, Goal.Follows p m → ∀ (obs : Machine.Obs) (a : HostBox.Request obs) (f : Func)
    (q : Node obs), @Switch obs m bs p a f q → f.mayDiverge = true

def Suffixes (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers) : Prop :=
  ∀ m, Goal.Follows p m → ∀ (obs : Machine.Obs) (a : HostBox.Request obs) (f : Func)
    (q : Node obs), @Switch obs m bs p a f q →
      let d := drivers obs (inputOf a)
      After (Constructor.machine p a.budget a.oracle d) (Tasks.initial a.fid q)
        (@job obs m p f a d)

variable {bs : List UInt8} {p : Schema.Program} {base drivers : Coverage.Drivers}
    {obs : Machine.Obs} {a : HostBox.Request obs} {f : Func} {q : Node obs}
    {R : Property}

theorem Switch.opened [Meaning] (dec : Raw.decodeAll bs = some p)
    (event : Switch bs p a f q) : ∃ c t, Opening p a q f c t := by
  have hit := event.reached
  simp only [Dispatch.read,EchoLock.decodeExact,dec] at hit
  obtain ⟨g,c,t,ok⟩ := Dispatch.handoff.mp hit
  cases Option.some.inj (ok.function.symm.trans event.index)
  exact ⟨c,t,ok⟩

theorem Certified.handoffs (dec : Raw.decodeAll bs = some p)
    (ok : Certified R bs p drivers) : Suffixes bs p drivers := by
  intro m law seen req g z event
  letI : Meaning := m
  obtain ⟨code,body⟩ := event.body
  have answer := ok.request (a := req) law event.index body event.typed event.requires
  rcases answer with ⟨_,bad,_⟩|⟨_,hit,_,_,safe,_⟩|⟨_,_,_,bad,_⟩
  · rw [event.reached] at bad
    contradiction
  · rw [event.reached] at hit
    cases hit
    obtain ⟨_,_,ready⟩ := event.opened dec
    exact (exactly ready).mp safe
  · rw [event.reached] at bad
    contradiction

/-- Ordinary results, resource refusals and the initial store are unchanged.
    A handoff on the totality path would contradict the service restriction. -/
theorem replaceValid [m : Meaning] (dec : Raw.decodeAll bs = some p)
    (scope : Services bs p) (jobs : Suffixes bs p drivers) (law : Goal.Follows p m)
    {u : HostReserve.VC.Input} {allow : Bool} {code : Raw.Block}
    (idx : p.fns[u.fid]? = some f) (body : f.body = some code)
    (typed : Static.Admissible p f u.args) (pre : Requires p f u.args)
    (finite : allow = false → f.mayDiverge = false)
    (old : Coverage.Valid bs p u f (base obs u) allow) :
    Coverage.Valid bs p u f (drivers obs u) allow := by
  obtain ⟨c,t,init,every⟩ := old
  refine ⟨c,t,init,?_⟩
  intro o rs
  have result := every o rs
  dsimp only at result ⊢
  cases hit : Dispatch.read bs (actual u o rs) with
  | ordinary answer =>
    rw [hit] at result
    cases answer <;> exact result
  | handoff z =>
    have event : Switch bs p (actual u o rs) f z := ⟨idx,⟨_,body⟩,typed,pre,hit⟩
    obtain ⟨_,_,ready⟩ := event.opened dec
    refine ⟨(exactly ready).mpr (jobs m law obs _ f z event),?_⟩
    intro total
    have no := finite total
    rw [scope m law obs _ f z event] at no
    contradiction

#print axioms Switch.opened
#print axioms Certified.handoffs
#print axioms replaceValid
end Makoto.S1.Cooperative.Network.Typed.Mixed
