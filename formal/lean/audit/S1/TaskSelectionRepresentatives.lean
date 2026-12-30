import TaskSelectionVerdict
import HostTaskMachine
import HostHeapQuiet

/-! Steering values are arbitrary. At a decoded instruction that
    makes no host call, the observable states require at most two
    representatives, one per possible grant. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Explore
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {Q V : Type} {obs : Obs} {D : Driver Q V obs}
    {p : Schema.Program} {q : Q} {f : Func} {b : Raw.Budget}
    {n : Nat} {c : Control} {s : State}

def resumeAt (p : Schema.Program) (q : Q) (f : Func) (b : Raw.Budget) (n : Nat)
    (c : Control) (s : State) (bit : Bool) (x : Machine.Choice obs) :=
  update p q f b n c (select (operation Raw.machine p f s c.live.stack) bit x)

def representatives (p : Schema.Program) (obs : Obs) (q : Q) (f : Func) (b : Raw.Budget) (n : Nat)
    (c : Control) (s : State) :=
  let dest := fun bit => resumeAt p q f b n c s bit (fallback obs)
  if atTop Raw.machine (heap p) c.live.stack then [dest false,dest true] else [dest false]

theorem destinations (D : Driver Q V obs) (quiet : atTop Raw.machine (Machine.marked p) c.live.stack = false)
    (y : Frame Q) :
    y ∈ representatives p obs q f b n c s ↔
      ∃ x : V, True ∧ resumeAt p q f b n c s (D.sample x).1 (D.sample x).2 = y := by
  constructor
  · have existsFor (bit : Bool) :
        ∃ x, D.sample x = (bit,fallback obs) := D.covers _
    simp only [representatives]
    split <;> intro h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    · rcases h with rfl | rfl
      · obtain ⟨v,eq⟩ := existsFor false
        exact ⟨v,trivial,by rw [eq]⟩
      · obtain ⟨v,eq⟩ := existsFor true
        exact ⟨v,trivial,by rw [eq]⟩
    · subst y
      obtain ⟨v,eq⟩ := existsFor false
      exact ⟨v,trivial,by rw [eq]⟩
  · rintro ⟨v,_,rfl⟩
    generalize D.sample v = pair
    obtain ⟨bit,x⟩ := pair
    simp only [representatives,resumeAt]
    rw [quietStep (x := x) (y := fallback obs) quiet]
    cases bit <;> split <;> simp_all

#print axioms destinations
end Makoto.S1.HostReserve.VC.Scheduled.Explore
