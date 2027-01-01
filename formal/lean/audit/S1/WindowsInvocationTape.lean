import WindowsOracleExact

/-! Reconstruct the actual ordered answers from a script after its
    final fork. Reject a later spawn even when the remaining answers
    happen to contain a true allocation flag. -/
namespace Makoto.S1.Cooperative.Network.Draws
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {V C : Type}

def plain : List (Network.Answer V) → Script V
  | [] => .done
  | a::xs => .step a (plain xs)

def pack (data : Explore.Tapes V) : Inputs V := fun i => plain (data i)

variable {cur : Raw.Cursor C} {p : Schema.Program} {s : System C V} {data : Explore.Tapes V}

theorem pickedPlain {v : Bool} {d : Choice V}
    (ok : pick cur p s (pack data) v = some d) :
    ∃ a, (data s.pool.current.id).head? = some a ∧
      d = ⟨a,pack (Explore.consume data s.pool.current.id),none⟩ := by
  have mem := (picked ok).1
  unfold choices pack at mem
  dsimp only at mem
  split at mem
  · contradiction
  cases f : forks cur p s <;> rw [f] at mem <;>
    cases h : data s.pool.current.id <;> simp only [h,plain] at mem <;> try contradiction
  rename_i a xs
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨a,rfl,?_⟩
  have eq : advance (pack data) s.pool.current.id (plain xs) =
      pack (Explore.consume data s.pool.current.id) := by
    funext i
    simp only [advance,pack,Explore.consume]
    split <;> simp [h]
  rw [← eq]
  rfl

variable [DecidableEq V] {b : Raw.Budget} {c : Codes V} {fuel : Nat}
    {alloc : Nat → Bool} {n : Nat} {z : Leaf C V}

theorem playedPlain (ok : play cur p b c fuel (pack data) s alloc n = some z) :
    z.bits = [] ∧ ∃ xs rest, z.rest = pack rest ∧
      Explore.Route cur p b c s z.order xs z.state ∧ Explore.Reads data z.order xs rest := by
  induction fuel generalizing data s z with
  | zero =>
    rw [play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    cases Option.some.inj ok
    exact ⟨rfl,[],data,rfl,.done h,.nil _⟩
  | succ fuel ih =>
    rw [play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    case returned =>
      cases Option.some.inj ok
      exact ⟨rfl,[],data,rfl,.done h,.nil _⟩
    case live =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨d,hit,last,ran,rfl⟩ := ok
      obtain ⟨a,head,rfl⟩ := pickedPlain hit
      obtain ⟨empty,xs,rest,endAt,path,reads⟩ := ih ran
      exact ⟨empty,a::xs,rest,endAt,.step h path,.cons head reads⟩

#print axioms pickedPlain
#print axioms playedPlain
end Makoto.S1.Cooperative.Network.Draws
