def claim {P : Prop} (_ : P) := P

-- Each closed fixture has one conditional. The linked reload theorem
-- discharges that conditional and the public statement carries its observation.
def walk (raw : Array Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | fuel+1, pc => do
    guard (start ≤ pc && (pc-start)%4 == 0)
    match ← Norito.Release.Bounds.decode cfg false start (start+4*raw.size) pc (← raw[(pc-start)/4]?) with
    | .ret => return []
    | .go next => walk raw fuel next
    | .call dest next => return (pc,dest) :: (← walk raw fuel next)
    | .choose next fail =>
      guard (pc == guardBranch && next == guardNext && fail == guardFail)
      walk raw fuel next
    | .abort => none
