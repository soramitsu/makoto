import GateEntryEvery

/-! An admissible oracle that always fails the random operation
    witnesses the absence of any uniform budget at entry. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def errors (obs : Obs) : Machine.Tape obs :=
  fun _ a => Host.fallback obs a.call a.initial

theorem retry (obs : Obs) (a : Host.State) (rs : Replies) (x : Int)
    (last : Host.State) (path : samples a (errors obs) rs) :
    GateLoop.run GateLive.inputs a rs ≠ .returned x last [] := by
  induction rs generalizing a with
  | nil => intro eq; contradiction
  | cons r rs ih =>
    obtain ⟨rfl,more⟩ := path
    have no : GateLoop.accepts (GateLoop.advance GateLive.inputs a (current a (errors obs))) = false := by
      rfl
    rw [GateLoop.run,if_neg (Bool.eq_false_iff.mp no)]
    exact ih _ more

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

theorem noWindow {c : Raw.Config Raw.Window} (all : Every p h c)
    (obs : Obs) (w : World) (steps n : Nat) (Q : Machine.Goal Raw.Window) :
    ¬ Machine.WP Raw.machine p h obs ⟨steps,3⟩ n c (Calls.boot h 6 blank ⟨steps,3⟩) w Q := by
  have safe := all obs w (errors obs) steps n
  intro wp
  specialize wp (errors obs)
  dsimp only at safe
  cases ran : drive Raw.machine (Machine.engine obs) p h ⟨steps,3⟩ n c
      ⟨Calls.boot h 6 blank ⟨steps,3⟩,w,errors obs⟩ with
  | rejected => rw [ran] at wp; contradiction
  | success ans =>
    rw [ran] at safe
    obtain ⟨_,_,rs,x,last,path,_,done,_⟩ := safe
    exact retry obs _ rs x last path done

end Makoto.S1.GateRaw.Entry
