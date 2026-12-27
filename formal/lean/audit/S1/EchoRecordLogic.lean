import EchoRecordBase
import StatsCounterSpec

/-! Transport a trace of local counter updates into both call logics.
    The suffix after the trace is arbitrary. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full Raw.Full.Goal Raw.Full.Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {g : Func} {Q : Store → Value → Prop}
  {s t : Store} {w : Window} {k : Spine Window} {n : Nat} {xs : Raw.Block}

private theorem pop (L : Logic p g Q) (empty : machine.rest w = [])
    (more : ∀ j, L.Go j k s) : L.Go n (.block w::k) s := by
  have view := machine.current w
  rw [empty] at view
  have found := Option.map_eq_none_iff.mp view
  intro c stack
  have eff : effect p g s c.live.stack = .ok {data := s} := by
    simp only [effect,effectAt,stack,found]
  refine L.move (fun w' r x next here did => by
    rw [stack] at here; cases here; rw [found] at did; cases did)
    (fun _ bad => by rw [eff] at bad; contradiction) ?_ ?_
  · intro d ran _ _
    rw [eff] at ran
    cases ran
    exact ⟨k,ends stack found,fun n' c' _ at' => more n' c' at'⟩
  · intro d v ran some _
    rw [eff] at ran
    cases ran
    contradiction

theorem Exec.logic (L : Logic p g Q) (trace : Exec p g xs s t n)
    {rest : Raw.Block} (code : machine.rest w = xs ++ rest)
    (more : ∀ u, machine.rest u = rest → ∀ j, L.Go j (.block u::k) t) :
    ∀ j, L.Go j (.block w::k) s := by
  induction trace generalizing w rest k with
  | @atom s t x simple did _ =>
    obtain ⟨next,found,tail⟩ := viewed (show machine.rest w = x::rest from code)
    have quiet : ∀ dst i args ghosts, x.kind ≠ .Call dst i args ghosts := by
      intro _ _ _ _ eq
      rw [eq] at simple
      contradiction
    have planEq : Raw.plan p {} x = .next := by
      cases x with
      | mk kind i span => cases kind <;> first | rfl | contradiction
    intro j
    refine instruct found quiet (by simp [did]) ?_ ?_
    · intro d ok _ _
      rw [did] at ok
      cases ok
      exact ⟨.block next::k,by rw [planEq]; rfl,fun j' _ => more next tail j'⟩
    · intro d v ok out
      rw [did] at ok
      cases ok
      contradiction
  | @branch s t i n sp test yes no b did _ _ ih =>
    obtain ⟨next,found,tail⟩ := viewed (show machine.rest w =
      ⟨.If test yes no,i,sp⟩::rest from code)
    intro j
    refine instruct found (by simp) (by simp [did]) ?_ ?_
    · intro d ok _ _
      rw [did] at ok
      cases ok
      refine ⟨_,rfl,fun j' _ => ?_⟩
      cases b <;> exact ih (rest := []) (by rw [List.append_nil]; exact machine.init _)
        (fun _ last _ => pop L last (more next tail)) j'
    · intro d v ok out
      rw [did] at ok
      cases ok
      contradiction
  | append _ _ ih₁ ih₂ =>
    rw [List.append_assoc] at code
    exact ih₁ code (fun _ tail => ih₂ tail more)
  | pad _ _ ih => exact ih code more

end Makoto.S1.EchoLock.Record
