import HostCellOptionListener
import HostTaskVariableInstall
import HostCellOptionResume

/-! All three listener services must pass the two
    constructors and their option switches on to the same clock.
    Exclude both possible accept sites independently of tick count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full Mutex.Accept
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

inductive Mode where
  | recorded
  | configured
  | resuming

def route (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (base : Mutex.Machine) : Mode → Mutex.Machine
  | .recorded => Listener.listener p level minimum slice base
  | .configured => Listener.Configured.install p level minimum slice worker base
  | .resuming => Listener.Configured.install p level minimum slice worker
      (returning p level minimum slice worker base)

variable {v : Mutex.Start} {p : Schema.Program} {level minimum slice : Nat}
    {worker : Raw.Budget} {base : Mutex.Machine}
open Listener.Configured

theorem aside (start : place Raw.machine v.ctrl.live.stack ≠ 25)
    (loop : place Raw.machine v.ctrl.live.stack ≠ 32) (copy : sharedCopy v = false) :
    (Listener.Configured.install p level minimum slice worker base).dispatch v =
      base.dispatch v := by
  have no : openAt p level v = none := by
    cases hit : openAt p level v with
    | none => rfl
    | some u => exact False.elim (start (setup hit).2.2.site)
  have away : loopTop v = false := by
    unfold loopTop
    split
    · rename_i l _ _ stack
      have diff : l.site ≠ 32 := by simpa only [stack,place] using loop
      simp [diff]
    · rfl
  have skip : ∀ b, receive p b v = none := by
    intro b
    cases hit : receive p b v with
    | none => rfl
    | some t =>
      obtain ⟨flag,u,x⟩ := t
      have found := (received hit).atSite
      simp [eligible,start,away] at found
  have stop : ∀ b, send p b worker v = none := by
    intro b
    cases hit : send p b worker v with
    | none => rfl
    | some t =>
      obtain ⟨u,c⟩ := t
      exact False.elim (Bool.noConfusion (copy.symm.trans (sent hit).copy))
  rw [ordinary no]
  simp [service,skip,stop]

theorem routed (mode : Mode)
    (old : (Listener.listener p level minimum slice base).dispatch v = base.dispatch v)
    (low : 0 < place Raw.machine v.ctrl.live.stack)
    (high : place Raw.machine v.ctrl.live.stack < 25) (copy : sharedCopy v = false) :
    (route p level minimum slice worker base mode).dispatch v = base.dispatch v := by
  have start : place Raw.machine v.ctrl.live.stack ≠ 25 := by omega
  have loop : place Raw.machine v.ctrl.live.stack ≠ 32 := by omega
  cases mode
  · exact old
  · exact aside start loop copy
  · exact (aside start loop copy).trans (early low (Nat.lt_trans high (by decide)))

theorem atSwitch {code : Raw.Block} {pc n : Nat} {k : Tasks.Kind}
    (ctrl : v.ctrl = frame code pc n) (check : scan k code pc = true) (mode : Mode) :
    (route p level minimum slice worker base mode).dispatch v = base.dispatch v := by
  obtain ⟨site,copy⟩ := away ctrl check
  apply routed mode (bypass ctrl check) _ _ copy <;> cases k <;> rw [site] <;> decide

#print axioms aside
#print axioms routed
#print axioms atSwitch
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
