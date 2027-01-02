import WindowsPreludeRunSolo

/-! Only the caller script gains a prefix. Each ordinary choice
    advances that prefix by one. After it, the very first spawn
    reads the original allocation index. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Denial Final)

variable {k : Nat} {early : Tape} {r : JoinResults} {no : Denial} {p : Schema.Program}
    {s : System Raw.Window Raw.Full.Value} {g : Bool} {d : Draws.Choice Raw.Full.Value}

def script (k : Nat) (early : Tape) (r : JoinResults) (no : Denial) :
    Draws.Inputs Raw.Full.Value := fun i =>
  let tail := Pauses.script k r no i
  if i = 1 then early.foldr Draws.Script.step tail else tail

def typedTape (k : Nat) (early : Tape) (r : JoinResults) (no : Denial) (g : Bool) :
    Explore.Tapes Raw.Full.Value := fun i =>
  let tail := Pauses.typedTape k r no g i
  if i = 1 then early ++ tail else tail

theorem consume {a : Network.Answer Raw.Full.Value} :
    Explore.consume (typedTape k (a::early) r no g) 1 = typedTape k early r no g := by
  funext i
  by_cases h : i = 1 <;> simp [Explore.consume,typedTape,h]

theorem pickedStep {a : Network.Answer Raw.Full.Value} (one : Alone s.pool)
    (hit : Draws.pick Raw.machine p s (script k (a::early) r no) g = some d) :
    Draws.forks Raw.machine p s = false ∧ d = ⟨a,script k early r no,none⟩ := by
  have agree : script k (a::early) r no 1 = .step a (script k early r no 1) := rfl
  have entry := (Draws.picked hit).1
  unfold Draws.choices at entry
  dsimp only at entry
  rw [one.1,agree] at entry
  split at entry
  · contradiction
  cases fork : Draws.forks Raw.machine p s <;> rw [fork] at entry
  · obtain rfl := List.mem_singleton.mp entry
    have next : Draws.advance (script k (a::early) r no) 1 (script k early r no 1) =
        script k early r no := by
      funext i
      by_cases h : i = 1 <;> simp [Draws.advance,script,h]
    rw [next]
    exact ⟨rfl,rfl⟩
  · contradiction

theorem pickedFork (one : Alone s.pool)
    (hit : Draws.pick Raw.machine p s (script k [] r no) g = some d) :
    d = ⟨request g,Draws.pack (Explore.consume (Pauses.typedTape k r no g) 1),some g⟩ := by
  have base : script k [] r no = Pauses.script k r no := by
    funext i
    simp [script]
  have capacity : (liveOthers s.pool).length + 1 < 4096 := by
    simp [liveOthers,one.2]
  have start : Pauses.script k r no 1 = .fork (request false)
      (Draws.plain (Pauses.tailFor k r no true)) (Draws.plain (Pauses.tailFor k r no false)) := rfl
  unfold Draws.pick Draws.choices at hit
  dsimp only at hit
  rw [base,one.1,start] at hit
  split at hit
  · contradiction
  cases fork : Draws.forks Raw.machine p s <;> rw [fork] at hit
  · contradiction
  simp only at hit
  rw [← Pauses.nextTapes]
  cases g <;> exact (Option.some.inj hit).symm

#print axioms consume
#print axioms pickedStep
#print axioms pickedFork
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
