import WindowsInvocationVerify

/-! The parent supplies one answer per yield on the successful arm.
    A refusal skips every yield and leaves the worker tape untouched. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Draws

open Invocation (Denial Final)

def parentTape (k : Nat) (r : JoinResults) : Tape :=
  request true :: yesArm :: (List.replicate k (encode unit {}) ++
    consume 2 :: supply unit r.parent.value r.parent.choices)

def tailFor (k : Nat) (r : JoinResults) (no : Denial) (g : Bool) : Tape :=
  if g then (parentTape k r).tail else (Declined.replies false [] no.out).tail

def typedTape (k : Nat) (r : JoinResults) (no : Denial) (g : Bool) (i : Nat) : Tape :=
  if i = 1 then request g :: tailFor k r no g else tapes r i

def script (k : Nat) (r : JoinResults) (no : Denial) : Inputs Raw.Full.Value := fun i =>
  if i = 1 then .fork (request false) (Draws.plain (tailFor k r no true)) (Draws.plain (tailFor k r no false))
  else Draws.plain (tapes r i)

variable {k : Nat} {p : Schema.Program} {entry : Nat} {r : JoinResults} {no : Denial}
    {seed : Seed} {g : Bool} {d : Choice Raw.Full.Value}

theorem nextTapes (k : Nat) (r : JoinResults) (no : Denial) (g : Bool) :
    advance (script k r no) 1 (Draws.plain (tailFor k r no g)) =
      pack (Explore.consume (typedTape k r no g) 1) := by
  funext i
  by_cases h : i = 1 <;> simp [advance,pack,Explore.consume,typedTape,script,h]

theorem startChoice
    (ok : Draws.pick Raw.machine p (initial Raw.machine p entry seed) (script k r no) g = some d) :
    d = ⟨request g,pack (Explore.consume (typedTape k r no g) 1),some g⟩ := by
  let s := initial Raw.machine p entry seed (V := Raw.Full.Value)
  unfold Draws.pick Draws.choices at ok
  dsimp only at ok
  split at ok
  · contradiction
  have atRoot : script k r no s.pool.current.id =
      .fork (request false) (Draws.plain (tailFor k r no true)) (Draws.plain (tailFor k r no false)) := rfl
  rw [atRoot] at ok
  cases f : Draws.forks Raw.machine p s <;> rw [f] at ok
  · contradiction
  rw [← nextTapes]
  cases g <;> exact (Option.some.inj ok).symm

theorem launchRead {fuel : Nat} {b : Raw.Budget} {c : Codes Raw.Full.Value}
    {alloc : Nat → Bool} {n : Nat} {z : Final}
    (ok : Draws.play Raw.machine p b c fuel (script k r no) (initial Raw.machine p entry seed)
      alloc n = some z) :
    z.bits = [alloc n] ∧ ∃ xs rest, z.rest = pack rest ∧
      Explore.Route Raw.machine p b c (initial Raw.machine p entry seed) z.order xs z.state ∧
      Explore.Reads (typedTape k r no (alloc n)) z.order xs rest := by
  cases fuel with
  | zero => contradiction
  | succ n' =>
    rw [Draws.play,show (initial Raw.machine p entry seed (V := Raw.Full.Value)).pool.stop = .live
        from rfl] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
    obtain ⟨d,hit,last,ran,rfl⟩ := ok
    cases startChoice hit
    obtain ⟨empty,xs,rest,endAt,path,reads⟩ := playedPlain ran
    exact ⟨congrArg (List.cons (alloc n)) empty,request (alloc n)::xs,rest,endAt,
      .step rfl path,.cons rfl reads⟩

#print axioms nextTapes
#print axioms startChoice
#print axioms launchRead
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
