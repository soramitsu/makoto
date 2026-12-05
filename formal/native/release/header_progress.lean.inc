-- The cost of a BL includes its target's checked upper bound. Darwin imports
-- consume one caller instruction under the recorded returning ABI contract.
def trace (code : Array Nat) : Nat → Nat → List (Nat × Bool) → Option (Nat × List Nat)
  | 0, _, _ => none
  | fuel+1, pc, branches => do
    guard (start ≤ pc && (pc-start)%4 == 0)
    let w ← code[(pc-start)/4]?
    let op ← Norito.Release.Bounds.decode headerEnv false start (start+4*code.size) pc w
    match op with
    | .ret => guard branches.isEmpty; return (1, [])
    | .abort => none
    | .go q =>
      let (cost, sites) ← trace code fuel q branches
      return (cost+1, sites)
    | .choose next target =>
      let (atPC, taken) :: tail := branches | none
      guard (atPC == pc)
      let (cost, sites) ← trace code fuel (if taken then target else next) tail
      return (cost+1, sites)
    | .call dst next =>
      guard (dst == wordEntry)
      let (cost, sites) ← trace code fuel next branches
      return (cost+wordBound+1, pc::sites)
