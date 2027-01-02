import WindowsOraclePrefix

/-! The exploration can include unrealizable combinations of scheduler
    choices. To claim an exact set of observations, exhibit a concrete
    seed for each member. The bits come from the leaf under review. -/
namespace Makoto.S1.Cooperative.Network.Draws
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {s : System C V} {data : Inputs V}
    {fuel : Nat} {leaves : List (Leaf C V)}

variable {A : Type} [DecidableEq A] {bs : List UInt8} {depth entry : Nat}
    {cases : List (Leaf Raw.Window V)} {seeds : List Seed}

def fromBits (bits : List Bool) (i : Nat) := bits[i]?.getD false

def witness (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (c : Codes V)
    (fuel : Nat) (data : Inputs V) (project : Leaf Raw.Window V → A)
    (candidate : Leaf Raw.Window V) (seed : Seed) : Bool :=
  match play Raw.machine p b c fuel data (initial Raw.machine p entry seed)
      (fromBits candidate.bits) 0 with
  | some z => decide (project (erase z) = project candidate)
  | none => false

def exactSet (bs : List UInt8) (depth : Nat) (b : Raw.Budget) (c : Codes V)
    (fuel : Nat) (data : Inputs V) (project : Leaf Raw.Window V → A) (seeds : List Seed) :
    Option (Schema.Program × Nat × List A) := do
  let p ← Raw.decodeAll bs
  let entry ← p.entry
  let zs ← verify bs depth b c fuel data
  guard (zs.all (fun z => seeds.any (witness p entry b c fuel data project z)))
  return (p,entry,zs.map project)

variable {project : Leaf Raw.Window V → A} {items : List A}

theorem exactChecked (ok : exactSet bs depth b c fuel data project seeds = some (p,entry,items)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    Registry.check bs depth entry = some p ∧
    ∃ zs, Covers p entry b c fuel data zs ∧ items = zs.map project ∧
      ∀ z ∈ zs, ∃ seed ∈ seeds, witness p entry b c fuel data project z seed = true := by
  simp only [exactSet,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨p,dec,i,root,zs,accepted,_,real,rfl,rfl,rfl⟩ := ok
  obtain ⟨q,j,rep,head,scan,all⟩ := universal accepted
  have same := (rep p).mp ((Raw.uniqueAt dec p).mpr rfl)
  subst q
  cases Option.some.inj (root.symm.trans head)
  exact ⟨rep,root,scan,zs,all,rfl,real⟩

theorem realizable (ok : exactSet bs depth b c fuel data project seeds = some (p,entry,items))
    (item : A) :
    item ∈ items ↔
      ∃ seed alloc n z,
        play Raw.machine p b c fuel data (initial Raw.machine p entry seed) alloc n = some z ∧
        play Raw.source p b c fuel data (initial Raw.source p entry seed) alloc n =
          some (sourceLeaf Raw.machine z) ∧ project (erase z) = item := by
  obtain ⟨_,_,_,zs,all,rfl,real⟩ := exactChecked ok
  constructor
  · intro mem
    obtain ⟨candidate,inTree,rfl⟩ := List.mem_map.mp mem
    obtain ⟨seed,_,hit⟩ := real candidate inTree
    unfold witness at hit
    split at hit
    · rename_i z played
      have src := sourcePlay played
      rw [start] at src
      exact ⟨seed,fromBits candidate.bits,0,z,played,src,of_decide_eq_true hit⟩
    · contradiction
  · rintro ⟨seed,alloc,n,z,played,_,rfl⟩
    obtain ⟨u,_,mem,ran,_⟩ := all seed alloc n
    cases Option.some.inj (ran.symm.trans played)
    exact List.mem_map_of_mem mem

theorem allOutcomes (ok : exactSet bs depth b c fuel data project seeds = some (p,entry,items))
    (test : A → Bool) :
    items.all test = true ↔
      ∀ seed (alloc : Nat → Bool) n z,
        play Raw.machine p b c fuel data (initial Raw.machine p entry seed) alloc n = some z →
        test (project (erase z)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro all seed alloc n z played
    have src := sourcePlay played
    rw [start] at src
    exact all _ ((realizable ok _).mpr ⟨seed,alloc,n,z,played,src,rfl⟩)
  · intro all x mem
    obtain ⟨seed,alloc,n,z,played,_,rfl⟩ := (realizable ok x).mp mem
    exact all seed alloc n z played

#print axioms realizable
#print axioms allOutcomes
#print axioms exactChecked
end Makoto.S1.Cooperative.Network.Draws
