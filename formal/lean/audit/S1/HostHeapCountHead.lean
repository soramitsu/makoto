import HostHeapCountControl
import HostHeapCountShape

/-! Enter the real loop frame and inspect the stored comparison.
    Each test takes two charged steps and four driver transitions.
    Exiting the loop returns the zero counter at the final tick. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def Header.outer (h : Header) (pc : Nat) : Spine Window := [.block ⟨h.code,pc⟩]
def Header.top (h : Header) (fresh : Bool) := Cont.loop h.loop .top fresh :: h.outer 2
def Header.guard (h : Header) := Cont.loop h.loop .head false :: h.outer 2
def Header.back (h : Header) := Cont.loop h.loop .body false :: h.outer 2
def Header.run (h : Header) (pc : Nat) := Cont.block ⟨h.body,pc⟩ :: h.back
def Header.choose (h : Header) (i : Nat) := if 0 < i then h.run 0 else h.outer 2

variable {j : Job} {h : Header} {fuel tick i : Nat} {r : Pool} {fresh : Bool}

theorem enter (ok : Active j.p j.f h j.e) (room : tick+2 ≤ j.b.steps)
    (later : j.runs fuel (tick+2) (h.top true) (starting j.e r true j.e.value)) :
    j.runs (fuel+2) tick (h.outer 0) (initial j.e r) := by
  apply linear (op := copy) (siteId := 0) (span := h.initial) (y := ⟨h.code,1⟩)
    (t := starting j.e r true j.e.value) rfl (by omega) rfl (fun _ _ => copied ok)
    (startShape ok ok.bound)
  exact instruction (op := h.kind) (siteId := 1) (span := h.enter) (y := ⟨h.code,2⟩)
    (m := .loop) (out := fun _ => starting j.e r true j.e.value) rfl (by omega)
    (fun _ _ => entered ok) rfl (fun _ => startShape ok ok.bound) (fun _ => later)

theorem decideGuard (ok : Active j.p j.f h j.e) (bound : i < 2^64)
    (later : j.runs fuel tick (h.choose i) (tested j.e r fresh i)) :
    j.runs (fuel+1) tick h.guard (tested j.e r fresh i) := by
  apply advance (m := if 0 < i then .enter else .next)
    (a := {condition := decide (0 < i)}) (out := fun _ => tested j.e r fresh i)
    rfl _ _ (fun _ => testShape ok bound) (fun _ => later)
  · intro grant x
    change strip (HostBox.ordinary _ (Machine.ordinary _
      (Calls.branch (tested j.e r fresh i).calls (.Copy 2)))) = _
    rw [branched]
    rfl
  · cases i <;> rfl

theorem checkedGuard (ok : Active j.p j.f h j.e) (bound : i < 2^64)
    (room : tick+2 ≤ j.b.steps)
    (later : j.runs fuel (tick+2) (h.choose i) (tested j.e r fresh i)) :
    j.runs (fuel+4) tick (h.top fresh) (starting j.e r fresh i) := by
  apply top (by omega) (startShape ok bound)
  apply linear (op := guardOp) (siteId := 2) (span := h.compare) (y := ⟨h.head,1⟩)
    (t := tested j.e r fresh i) rfl (by omega) rfl (fun _ _ => compared ok)
    (testShape ok bound)
  exact pop rfl (testShape ok bound) (decideGuard ok bound later)

theorem exitLoop (ok : Active j.p j.f h j.e)
    (last : tick+1 = j.b.steps) (draws : r.cursor = j.last) :
    j.runs (fuel+1) tick (h.outer 2) (tested j.e r fresh 0) := by
  let c := j.cfg tick (h.outer 2)
  let s := tested j.e r fresh 0
  have room : spent machine j.b c = false := by
    change (true && decide (j.b.steps ≤ tick)) = false
    simp [← last]
  have control : Raw.step machine j.p j.b {} c = ⟨.ret,.returned,j.cfg (tick+1) (h.outer 3)⟩ := by
    have pos : machine.fetch ⟨h.code,2⟩ = some (⟨leave,7,h.leave⟩,⟨h.code,3⟩) := rfl
    have enough : ¬tick+1 > j.b.steps := by omega
    simp only [Raw.step,Raw.dispatch,c,Job.cfg,Header.outer,pos,Raw.fetch,
      Bool.and_false,Bool.false_eq_true,ite_false,enough]
    rfl
  change VC.generate machine j.p j.f j.obs j.b false j.post (fuel+1) c s
  rw [VC.generate,VC.step,if_neg (by rw [room];decide)]
  intro grant x
  change VC.follow machine j.p j.b false j.post _ c (site j.p s leave grant x)
  unfold s
  rw [returned ok]
  simp only [VC.follow,control]
  exact ⟨testShape ok (by decide),finished ok,rfl,last,draws⟩

#print axioms enter
#print axioms decideGuard
#print axioms checkedGuard
#print axioms exitLoop

end Makoto.S1.HostReserve.VC.Count
