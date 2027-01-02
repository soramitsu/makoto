import WindowsInvocationTape

/-! Derive both branches from completed typed executions. Only the
    allocation stream can select the handle. The worker tape is
    untouched when creation fails. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Draws

abbrev Denial := Declined.Receipt Raw.Window
abbrev Final := Draws.Leaf Raw.Window Raw.Full.Value

def tailFor (r : JoinResults) (no : Denial) (g : Bool) : Tape :=
  if g then (parentTape r).tail else (Declined.replies false [] no.out).tail

def typedTape (r : JoinResults) (no : Denial) (g : Bool) (i : Nat) : Tape :=
  if i = 1 then request g :: tailFor r no g else tapes r i

def script (r : JoinResults) (no : Denial) : Inputs Raw.Full.Value := fun i =>
  if i = 1 then .fork (request false) (Draws.plain (tailFor r no true)) (Draws.plain (tailFor r no false))
  else Draws.plain (tapes r i)

variable {p : Schema.Program} {entry : Nat} {r : JoinResults} {no : Denial}
    {seed : Seed} {g : Bool} {d : Choice Raw.Full.Value}

theorem nextTapes (r : JoinResults) (no : Denial) (g : Bool) :
    advance (script r no) 1 (Draws.plain (tailFor r no g)) =
      pack (Explore.consume (typedTape r no g) 1) := by
  funext i
  by_cases h : i = 1 <;> simp [advance,pack,Explore.consume,typedTape,script,h]

theorem startChoice
    (ok : Draws.pick Raw.machine p (initial Raw.machine p entry seed) (script r no) g = some d) :
    d = ⟨request g,pack (Explore.consume (typedTape r no g) 1),some g⟩ := by
  let s := initial Raw.machine p entry seed (V := Raw.Full.Value)
  unfold Draws.pick Draws.choices at ok
  dsimp only at ok
  split at ok
  · contradiction
  have atRoot : script r no s.pool.current.id =
      .fork (request false) (Draws.plain (tailFor r no true)) (Draws.plain (tailFor r no false)) := rfl
  rw [atRoot] at ok
  cases f : Draws.forks Raw.machine p s <;> rw [f] at ok
  · contradiction
  rw [← nextTapes]
  cases g <;> exact (Option.some.inj ok).symm

theorem launchRead {fuel : Nat} {b : Raw.Budget} {c : Codes Raw.Full.Value}
    {alloc : Nat → Bool} {n : Nat} {z : Final}
    (ok : Draws.play Raw.machine p b c fuel (script r no) (initial Raw.machine p entry seed)
      alloc n = some z) :
    z.bits = [alloc n] ∧ ∃ xs rest, z.rest = pack rest ∧
      Explore.Route Raw.machine p b c (initial Raw.machine p entry seed) z.order xs z.state ∧
      Explore.Reads (typedTape r no (alloc n)) z.order xs rest := by
  cases fuel with
  | zero => contradiction
  | succ k =>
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
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
