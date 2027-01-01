import WindowsRetryLift

/-! Choose the adaptive reply source first. If the first successful
    nonzero sample is never reached, every finite run stops at a limit.
    Otherwise a single bound suffices across all allocation oracles. -/
namespace Makoto.S1.WindowsSource.Launch.Retry
open Schema Raw.Full HostLive HostReserve HostReserve.Bridge
open GateRaw GateRaw.Entry GateRaw.Entry.Fixed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

variable {bs : List UInt8} {p : Schema.Program} {h : Func}
    {obs : Obs} {world : World} {tape : Machine.Tape obs}
    {ctl : Raw.Config Raw.Window} {next steps fuel : Nat} {o : HostBox.Oracle}

def Executes (bs : List UInt8) (w : World) (tape : Machine.Tape obs)
    (next : Nat) (o : HostBox.Oracle) :=
  ∃ steps fuel out, HostReserve.entry bs (request w tape next o steps fuel) = .success out

def Waiting (bs : List UInt8) (w : World) (tape : Machine.Tape obs) :=
  ∀ next o steps fuel, ∃ site ticks,
    HostReserve.entry bs (request w tape next o steps fuel) = .rejected .limit site ticks

def Enough (bs : List UInt8) (h : Func) (w : World) (tape : Machine.Tape obs) :=
  ∀ rs x last, samples GateLoop.initial tape rs →
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x last [] →
    1 ≤ x ∧ x ≤ 255 ∧ ∃ bound : Nat, ∀ steps fuel, bound ≤ steps → bound ≤ fuel →
      ∀ next o, Paid bs h (request w tape next o steps fuel)
        (GateLive.charge w rs.length) (drop tape rs.length)

structure Behavior (bs : List UInt8) (h : Func) (w : World) (tape : Machine.Tape obs) : Prop where
  success : ∀ next o, Executes bs w tape next o ↔ Hit tape
  noHit : ¬ Hit tape → Waiting bs w tape
  eventual : Enough bs h w tape

theorem criterion {direct : Runs obs}
    (main : Criterion direct (result p h 6 3 blank ctl world tape) world tape)
    (exactRun : ∀ next o steps fuel, Match bs h (request world tape next o steps fuel)
      (result p h 6 3 blank ctl world tape steps fuel)) :
    Behavior bs h world tape := by
  have limits (no : ¬ Hit tape) : Waiting bs world tape := by
    intro start oracle n k
    obtain ⟨site,ticks,reject⟩ := (main.noHit no).2 n k
    have bound := exactRun start oracle n k
    rw [reject] at bound
    exact ⟨site,ticks,bound⟩
  refine ⟨?_,limits,?_⟩
  · intro start oracle
    constructor
    · rintro ⟨n,k,out,returning⟩
      apply Classical.byContradiction
      intro no
      obtain ⟨_,_,stopped⟩ := limits no start oracle n k
      rw [returning] at stopped
      contradiction
    intro hit
    obtain ⟨n,k,out,returning⟩ := main.mainIff.mpr hit
    have bound := exactRun start oracle n k
    rw [returning] at bound
    exact ⟨n,k,_,bound⟩
  intro rs x last inputs done
  obtain ⟨lo,hi,bound,both⟩ := main.eventual rs x last inputs done
  exact ⟨lo,hi,bound,fun n k time fuel start oracle =>
    paid (exactRun start oracle n k) (both n k time fuel).2⟩

theorem source (read : Raw.decodeAll bs = some p) (absent : Bridge.absent p = true)
    (ok : GateRaw.Entry.verify bs = true) :
    ∃ h, p.entry = some 6 ∧ p.fns[6]? = some h ∧
      ∀ (v : Obs) w (rs : Machine.Tape v), Behavior bs h w rs := by
  obtain ⟨q,f,g,draw,main,same,index,_,slot,_,beginAt,_,prepare,all⟩ := Fixed.sound ok
  cases (same p).mp (Raw.represents read)
  refine ⟨g,index,slot,?_⟩
  intro v w rs
  exact criterion (all v w rs) fun _ _ _ _ => lift read absent slot beginAt prepare

#print axioms criterion
#print axioms source
end Makoto.S1.WindowsSource.Launch.Retry
