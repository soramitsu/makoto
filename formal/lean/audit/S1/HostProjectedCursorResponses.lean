import HostProjectedCursorHost
import HostProjectedOrdinaryBodiesPackage

/-! Keep the observed response and the cursor result together.
    The payload, history, final store and advice all belong to the same
    typed answer. Refusals retain the original site and tick count. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies.Dual
open Schema Raw Raw.Full Cooperative.Network
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {f : Func}
    {a : HostBox.Request obs} {out : Answer Raw.Window (HostBox.Memory obs) Full.Value}

open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
open Goal.WindowsMeaning
variable {i : Nat} {args : List Full.Value} {bytes : List UInt8} {table : Table}
    [law : Goal.Meaning]

def Returned (bytes : List UInt8) (p : Schema.Program) (table : Table)
    (f : Func) (a : HostBox.Request obs) :=
  Success bytes p table f a ∧
  ∃ result, HostReserve.entry bytes a = .success result ∧ Driven p f a result ∧
    Static.Has p false f.ret result.value ∧ (f.ret = .Unit → result.value = Full.unit) ∧
    Goal.Promises p f a.args result.memory.host.calls.live.store result.value

def Stopped (bytes : List UInt8) (p : Schema.Program) (f : Func) (a : HostBox.Request obs) :=
  Typed.Mixed.Refused bytes p a ∧
  ∃ site ticks, HostReserve.entry bytes a = .rejected .limit site ticks ∧
    Limited p f a site ticks

theorem returned (idx : p.fns[a.fid]? = some f) (ok : Success bytes p table f a) :
    Returned bytes p table f a := by
  obtain ⟨answer,_,run,entry,_,_,promises⟩ := ok.1
  obtain ⟨typed,void,_⟩ := ok.2.1 answer run
  exact ⟨ok,answer,entry,driven idx run,typed,void,promises⟩

omit law in
theorem stopped (idx : p.fns[a.fid]? = some f) (no : Typed.Mixed.Refused bytes p a) :
    Stopped bytes p f a := by
  refine ⟨no,?_⟩
  obtain ⟨site,ticks,_,run,entry⟩ := no
  exact ⟨site,ticks,entry,limited idx run⟩

def Responses (bytes : List UInt8) (p : Schema.Program)
    (table : Table) (i : Nat) (f : Func) (args : List Full.Value) :=
  ∀ next input,
    (∀ (b : Raw.Budget) (host : HostLive.Machine.Obs) w fuel oracle tape,
      let req := actual (obs := host) ⟨i,args,b,fuel,next,w,input⟩ oracle tape
      Returned bytes p table f req ∨ Stopped bytes p f req) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
      depth ≤ b.depth → steps ≤ b.steps →
        ∀ (host : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle tape, Returned bytes p table f
            (actual (obs := host) ⟨i,args,b,fuel,next,w,input⟩ oracle tape))

theorem responses (idx : p.fns[i]? = some f)
    (exec : Executions bytes p table i f args) : Responses bytes p table i f args := by
  intro next input
  obtain ⟨safe,total⟩ := exec next input
  constructor
  · intro b host w fuel oracle tape
    rcases safe b host w fuel oracle tape with yes|no
    · exact .inl (returned idx yes)
    exact .inr (stopped idx no)
  intro finite
  obtain ⟨d,s,complete⟩ := total finite
  exact ⟨d,s,fun b deep long host w fuel room oracle tape =>
    returned idx (complete b deep long host w fuel room oracle tape)⟩

#print axioms returned
#print axioms stopped
#print axioms responses
end Makoto.S1.HostReserve.Projected.OrdinaryBodies.Dual
