import WindowsInvocationVerify
import HostHeapBoundedCalls

/-! A program without a byte reader cannot observe the input stream.
    A successful execution on a different stream reproduces every
    stored frame, argument transfer, return value and advice. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
open Schema Raw.Full
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def quiet (p : Schema.Program) : Bool := Bounded.closed p

def withInput (w : Calls.Good) (i : Calls.Oracle) : Calls.Good :=
  {w with memory := Bounded.replace i w.memory, history := w.history.map (Bounded.replace i)}

variable {p : Schema.Program} {f : Func} {s : Calls.State} {cfg : Raw.Config Raw.Window}
    {b : Raw.Budget} {fuel : Nat} {w : Calls.Good}

theorem effectInput {k : Raw.Spine Raw.Window} {d : Calls.Change}
    (shut : quiet p = true) (ok : effectAt Raw.machine Calls.engine p f s k = .ok d)
    (i : Calls.Oracle) :
    effectAt Raw.machine Calls.engine p f {s with input := i} k = .ok (Bounded.changed i d) := by
  have same : Depth.Tracks (Bounded.changed i) (effectAt Raw.machine Calls.engine p f s k)
      (effectAt Raw.machine Calls.engine p f {s with input := i} k) := by
    cases k with
    | nil => exact .inr rfl
    | cons fr rest =>
      cases fr with
      | loop l phase _ =>
        cases phase <;> first | exact .inr rfl | exact Bounded.branch
      | block x =>
        simp only [effectAt]
        cases Raw.machine.fetch x with
        | none => exact .inr rfl
        | some q => exact Bounded.perform shut
  rw [ok] at same
  exact same.resolve_left (by intro h; contradiction)

theorem driveInput (shut : quiet p = true)
    (ok : Raw.Full.drive Raw.machine Calls.engine p f b fuel cfg s = .success w)
    (i : Calls.Oracle) :
    Raw.Full.drive Raw.machine Calls.engine p f b fuel cfg {s with input := i} =
      .success (withInput w i) := by
  induction fuel generalizing cfg s w with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    rename_i room
    split at ok <;> try contradiction
    rename_i d effect
    have changed := effectInput shut effect i
    split at ok <;> try contradiction
    rename_i shape
    have good : Calls.engine.shape p f (Bounded.changed i d).data = true := shape
    simp only [if_neg room,changed,good,if_true]
    split at ok <;> try contradiction
    · rename_i status none
      cases rest : Raw.Full.drive Raw.machine Calls.engine p f b n
          (Raw.step Raw.machine p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        have next := ih rest
        simp only [Bounded.changed,Bounded.replace,status,none,next]
        rfl
    · rename_i v status val
      split at ok <;> try contradiction
      rename_i accepted
      cases ok
      have fin : Calls.engine.finish p f {d.data with input := i} v = true := accepted
      simp only [Bounded.changed,Bounded.replace,status,val,fin,if_true]
      rfl

theorem enterInput {fid : Nat} {args : List Raw.Full.Value} {old : Calls.Oracle}
    (shut : quiet p = true) (ok : Calls.enter p fid args b fuel old = .success w)
    (i : Calls.Oracle) : Calls.enter p fid args b fuel i = .success (withInput w i) := by
  unfold Calls.enter at ok ⊢
  split at ok <;> try contradiction
  rename_i deep
  rw [if_neg deep]
  split at ok <;> try contradiction
  rename_i f cfg fn init
  split at ok <;> try contradiction
  rename_i store prep
  exact driveInput shut ok i

#print axioms effectInput
#print axioms driveInput
#print axioms enterInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Stdin
