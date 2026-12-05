-- Replay the chosen branch predicates and retain every internal call at its actual PC.
def trace (env : Norito.Native.Flow.Env) (start : Nat) (raw : Array Nat) :
    Nat → Nat → List (Nat × Bool) → Option (List (Nat × Nat))
  | 0, _, _ => none
  | fuel+1, pc, guards => do
    guard (start ≤ pc && (pc-start)%4 == 0)
    let w ← raw[(pc-start)/4]?
    match ← Norito.Release.Bounds.decode env false start (start+4*raw.size) pc w with
    | .ret => guard guards.isEmpty; return []
    | .go q => trace env start raw fuel q guards
    | .abort => none
    | .choose next dest =>
      let (atPC, taken) :: more := guards | none
      guard (atPC == pc)
      trace env start raw fuel (if taken then dest else next) more
    | .call dest next => return (pc,dest) :: (← trace env start raw fuel next guards)

def propositionOf {p : Prop} (_ : p) := p

-- The public header result retains the specific branch predicates supplied by the ABI.
def HeaderDone (od sd out schema : BitVec 64) (bytes : BitVec 128)
    (capacity layout offset size : BitVec 64) : Prop :=
  ∃ n fuel sites,
    (HeaderProgress.trace HeaderProgress.raw fuel HeaderProgress.start
       (HeaderGuardsPlain.evaluated od sd out schema bytes capacity layout offset size) = some (n,sites) ∨
     HeaderProgress.trace HeaderProgress.raw fuel HeaderProgress.start
       (HeaderGuardsPadded.evaluated od sd out schema bytes capacity layout offset size) = some (n,sites)) ∧
    HeaderProgress.WordReturns
