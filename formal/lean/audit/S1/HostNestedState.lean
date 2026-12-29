import HostFlowPositions

/-! A nested activation with no borrowed inputs. The saved control and
    caller stack, remaining depth and return destination remain explicit. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full
set_option autoImplicit false

def pos (saved : List (Raw.Frame Window)) (i : Nat) (x : Window) (n : Nat)
    (spine : Raw.Spine Window) : Raw.Config Window :=
  ⟨⟨i,.block x :: spine,false,false⟩,saved,n⟩

def active (outer : List Calls.Act) (dst : Option Nat) (room : Nat) (input : Calls.Oracle)
    (i : Nat) (s : Store) : Calls.State :=
  ⟨⟨i,s,[],[],dst⟩,input,outer,room⟩

theorem time {k : StmtKind} {site i n : Nat} {sp : Schema.Span}
    {x y : Window} {b : Raw.Budget} {spine : Raw.Spine Window} {saved : List (Raw.Frame Window)}
    (found : machine.fetch x = some (⟨k,site,sp⟩,y))
    (fresh : spent machine b (pos saved i x n spine) = false) : n < b.steps := by
  simp [spent,pos,found] at fresh
  omega

#print axioms time
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
