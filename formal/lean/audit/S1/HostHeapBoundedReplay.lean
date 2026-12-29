import HostHeapBoundedEffect

/-! Replay the entire checked tree with a fresh input stream, world,
    observation and draw offset. Every limit or fault is rejected,
    including an exhausted budget in one arm of a loop or recursive call. -/
namespace Makoto.S1.HostReserve.VC.Bounded
open Schema Raw Full HostLive HostBox
open Depth (Tracks)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev Result := Full.Value → Bool

def post (test : Result) : Test Window := fun _ _ => test

variable {obs other : Obs} {p : Schema.Program} {f : Func} {b : Budget}
  {c : Config Window} {s : State} {x : Context} {n : Nat} {test : Result}

theorem move {a d : X Change} {rest later : Rest Window}
    (ih : ∀ c s, rest c s = true → later c (shift x s) = true)
    (same : Tracks (shifted x) a d)
    (ok : VC.next machine p b false (post test) rest c a = true) :
    VC.next machine p b false (post test) later c d = true := by
  rcases same with rfl|rfl
  · contradiction
  cases a with
  | error => simp [VC.next] at ok
  | ok v =>
    simp only [VC.next,Bool.and_eq_true,shifted] at ok ⊢
    refine ⟨ok.1,?_⟩
    cases st : (Raw.step machine p b v.advice c).status <;> cases ret : v.result <;>
      simp only [st,ret,Bool.and_eq_true] at ok ⊢ <;>
      first | exact ok.2 | exact ih _ _ ok.2 | exact False.elim (Bool.false_ne_true ok.2)

theorem replay (shut : closed p = true)
    (ok : VC.check machine p f obs b false (post test) n c s = true) :
    VC.check machine p f other b false (post test) n c (shift x s) = true := by
  induction n generalizing c s with
  | zero => contradiction
  | succ n ih =>
    rw [VC.check] at ok ⊢
    cases room : spent machine b c <;> simp only [room,ite_true,Bool.false_eq_true,ite_false] at ok ⊢
    cases quiet : atTop machine (Machine.marked p) c.live.stack <;>
      simp only [quiet,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok ⊢
    refine ⟨move (fun c s => ih (c := c) (s := s)) (effect shut quiet) ok.1,?_⟩
    cases tag : atTop machine (heap p) c.live.stack <;>
      simp only [tag,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or] at ok ⊢
    exact move (fun c s => ih (c := c) (s := s)) (effect shut quiet) ok.2

#print axioms move
#print axioms replay

end Makoto.S1.HostReserve.VC.Bounded
