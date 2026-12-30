import HostProjectedClockPackage

/-! A faulting projected run cannot produce a scheduled return.
    Compare all three outcomes of the package dispatcher at any budget. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive HostReserve
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat} {obs : Machine.Obs}
    {f : Func} {a : HostBox.Request obs} {d : Driver obs}

def Stopped (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (why : Raw.Full.Fault) (site ticks : Nat) : Prop :=
  Projected.enter p a = .rejected why site ticks ∧
  Projected.entry bs a = .rejected why site ticks ∧
  ∀ codes seed, launch Raw.machine p a codes seed = none ∧ launch Raw.source p a codes seed = none

theorem stopped {why : Raw.Full.Fault} {site ticks : Nat} (read : Raw.decodeAll bs = some p)
    (bad : Projected.enter p a = .rejected why site ticks) : Stopped bs p a why site ticks := by
  refine ⟨bad,by simpa only [Projected.entry,read] using bad,?_⟩
  intro codes seed
  constructor
  · cases ok : launch Raw.machine p a codes seed with
    | none => rfl
    | some log =>
      obtain ⟨out,hit,_⟩ := Projection.launchIff.mp ok
      rw [bad] at hit
      contradiction
  unfold launch
  unfold Projected.enter at bad
  rw [← Raw.initial Raw.machine]
  split at bad
  · rename_i zero; simp [zero]
  rename_i depth
  rw [if_neg depth]
  cases idx : p.fns[a.fid]? with
  | none => rfl
  | some f =>
    cases hit : Raw.beginAt Raw.machine p a.fid with
    | none => rfl
    | some q =>
      simp only [idx,hit] at bad
      simp only [Option.map_some]
      cases init : Calls.prepare p f a.args with
      | none => rfl
      | some m =>
        simp only [init] at bad
        have sourceRun : Raw.Full.drive Raw.source (Projected.engine obs a.oracle) p f
            a.budget a.fuel (Raw.erase Raw.machine q) (HostBox.start a f m) =
            .rejected why site ticks := by
          rw [← Raw.Full.simulates,bad]
          rfl
        have atSource : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
          rw [← Raw.initial Raw.machine,hit]
          rfl
        rw [Typed.start seed atSource]
        exact rejected (compatible obs a.oracle) (t := {}) sourceRun

def Aligned (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (a : HostBox.Request obs)
    (f : Func) (d : Driver obs) : Prop :=
  Clock.Package.Classified bs p ids a f d ∧
  match Dispatch.read bs a with
  | .ordinary (.success out) => Scheduled bs p a f out
  | .ordinary (.rejected why site ticks) => why = .limit ∧ Stopped bs p a why site ticks
  | .handoff r => Stopped bs p a .invalid
      (Raw.Full.place Raw.machine r.ctrl.live.stack) (r.ctrl.ticks+1)

theorem aligned (noneAt : absent p = true) (uniq : ∀ q, Raw.Represents bs q ↔ q = p)
    (idx : p.fns[a.fid]? = some f) (done : Clock.Package.Classified bs p ids a f d) :
    Aligned bs p ids a f d := by
  refine ⟨done,?_⟩
  unfold Clock.Package.Classified at done
  have read : Raw.decodeAll bs = some p := by
    cases h : Raw.decodeAll bs with
    | none => simp [Dispatch.read,EchoLock.decodeExact,h] at done
    | some q => rw [(uniq q).mp (Raw.represents h)]
  cases choice : Dispatch.read bs a with
  | ordinary answer =>
    cases answer with
    | success out =>
      rw [choice] at done
      exact scheduled uniq idx (Projected.earlier done.2.1)
    | rejected why site ticks =>
      rw [choice] at done
      obtain ⟨rfl,cut,_⟩ := done
      exact ⟨rfl,stopped read ((same noneAt).trans (Prefix.limitIff.mpr cut))⟩
  | handoff r =>
    rw [choice] at done
    exact stopped read ((same noneAt).trans done.2.2.1)

#print axioms stopped
#print axioms aligned
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection
