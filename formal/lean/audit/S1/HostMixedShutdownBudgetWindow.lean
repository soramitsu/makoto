import HostMixedShutdownBudgetRun
import DataFullDrive

/-! A funded prefix passes the concrete interpreter's spent guard.
    A lock call may be replaced by its separately executed callback
    and still resume with all caller and loop reserves intact. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

variable {t : Tokens} {w : Config Window} {cur next : Window} {rest : Spine Window}

theorem fresh (h : Paid p b t c) : Full.spent source b c = false := by
  obtain ⟨⟨fid,stack,waited,unlock⟩,saved,ticks⟩ := c
  obtain ⟨ns,more⟩ := t
  obtain ⟨d,n,m,active,_,enough,_⟩ := h
  dsimp only at active enough
  cases active with
  | empty => rfl
  | block part _ =>
    cases part with
    | nil => rfl
    | cons =>
      simp [Full.spent,source,uncons]
      omega
  | @loop _ _ _ _ _ _ phase =>
    cases phase with
    | head | body => rfl
    | top =>
      rw [phaseTop] at enough
      simp [Full.spent]
      omega

theorem notSpent (h : Paid p b t (erase machine w)) :
    Full.spent machine b w = false := by
  have free := fresh h
  cases stack : w.live.stack with
  | nil => simp [Full.spent,stack]
  | cons first tail =>
    cases first with
    | block cur =>
      simp [Full.spent,erase,eraseFrame,eraseCont,stack,source,machine,← fetchWindow] at free
      simpa [Full.spent,stack,machine] using free
    | loop _ phase =>
      cases phase with
      | top => simpa [Full.spent,erase,eraseFrame,eraseCont,stack] using free
      | head | body => simp [Full.spent,stack]

theorem window (atSite : w.live.stack = .block cur::rest)
    (hit : machine.fetch cur = some (stmt,next)) :
    (erase machine w).live.stack = .block (stmt::machine.rest next)::rest.map (eraseCont machine) := by
  have first := fetchWindow cur
  change advance cur = _ at hit
  rw [hit] at first
  have same : machine.rest cur = stmt::machine.rest next := by
    change _ = uncons (machine.rest cur) at first
    cases h : machine.rest cur with
    | nil => rw [h] at first; contradiction
    | cons x xs =>
      rw [h] at first
      cases first
      rfl
  simp [erase,eraseFrame,eraseCont,atSite,same]

def resume (w : Config Window) (next : Window) (rest : Spine Window) (ticks : Nat) :=
  {w with live := {w.live with stack := .block next::rest,waited := false}, ticks := w.ticks+1+ticks}

theorem callback (paid : Paid p b t (erase machine w))
    (atSite : w.live.stack = .block cur::rest)
    (hit : machine.fetch cur = some (stmt,next))
    (found : plan p {} stmt = .call i true false code)
    (charge : k ≤ 26) : Paid p b t (erase machine (resume w next rest k)) := by
  obtain ⟨d,n,m,active,prev,enough,room⟩ := paid
  rw [window atSite hit] at active
  cases active with
  | block part remaining =>
    cases part with
    | cons head later =>
      have fit := head {}
      rw [found] at fit
      cases fit with
      | @call _ _ n _ _ _ _ _ _ =>
        have extra : 26 ≤ callCost true n := lockRoom
        refine ⟨_,_,_,.block later remaining,prev,?_,room⟩
        simp only [erase,resume] at enough ⊢
        omega

#print axioms fresh
#print axioms notSpent
#print axioms window
#print axioms callback
end Makoto.S1.Raw.EchoBudget
