import WindowsOracleExact

/-! A single ordinary task receives only the answers computed by the
    typed execution. The expected leaf has the entire script consumed. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C V : Type}

def script (xs : List (Answer V)) : Draws.Inputs V :=
  fun i => if i = 1 then xs.foldr Draws.Script.step .done else .done

def leaf (seed : Seed) (v : V) (ticks count : Nat) : Draws.Leaf C V :=
  ⟨final seed v ticks,script [],List.replicate count 1,[]⟩

theorem advance (xs : List (Answer V)) (a : Answer V) :
    Draws.advance (script (a :: xs)) 1 (xs.foldr Draws.Script.step .done) = script xs := by
  funext i
  by_cases h : i = 1 <;> simp [Draws.advance,script,h]

#print axioms advance
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
