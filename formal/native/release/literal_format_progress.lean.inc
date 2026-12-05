-- Replay the actual chosen branches, including the two comparisons in each
-- disjoint-copy dispatch. Darwin memcpy returns atomically under its ABI contract.
def walk (env : Norito.Native.Flow.Env) (start : Nat) (raw : Array Nat) :
    Nat → Nat → List (Nat × Bool) → Option (List (Nat × Nat))
  | 0, _, _ => none
  | fuel+1, pc, guards => do
    guard (start ≤ pc && (pc-start)%4 == 0)
    let w ← raw[(pc-start)/4]?
    match ← Norito.Release.Bounds.decode env false start (start+4*raw.size) pc w with
    | .ret => guard guards.isEmpty; return []
    | .go q => walk env start raw fuel q guards
    | .abort => none
    | .choose next dest =>
      let (site,taken) :: more := guards | none
      guard (site == pc)
      walk env start raw fuel (if taken then dest else next) more
    | .call dest next => return (pc,dest) :: (← walk env start raw fuel next guards)

def ofProof {p : Prop} (_ : p) := p

-- STUR WZR,[X29,#-4] initializes both two-byte private caches. SUB
-- passes X29-2 and X29-4 to the helper, keeping the three slice descriptors.
def wrap (pc : Nat) (raw : Array Nat) : Option (Nat × Bool × Bool) := do
  guard (raw.size == 10)
  guard (raw.extract 0 6 == #[0xd10083ff,0xa9017bfd,0x910043fd,0xb81fc3bf,0xd1000ba3,0xd10013a4])
  guard (raw.extract 7 10 == #[0xa9417bfd,0x910083ff,0xd65f03c0])
  let bl ← raw[6]?
  guard (bl >>> 26 == 37)
  return (← Norito.Native.Flow.target (pc+24) (bl%2^26) 26,false,false)
