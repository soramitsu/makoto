import OpenCoreSafety

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/- Direct semantics uses plain machine prefixes, actual calls and
the declared return contract. No verification condition, invariant,
fuel, assertion flag, or fixed transition count appears here. -/
def Direct (p : Schema.Program) (i : Nat) (xs : List Int) (c : Config) :=
  (∃ u n, Prefix p c n ⟨[],u⟩ ∧ Satisfies p i xs u (result p i ⟨[],u⟩)) ∧
  (∀ m d l t, Prefix p c m d → step p d = some (l,t) → Machine.Valid p l)

variable {p : Schema.Program} {i : Nat} {xs : List Int} {c d : Config} {n : Nat} {u : State}

theorem rewind (path : Prefix p c n d)
    (valid : ∀ m a l b, Prefix p c m a → step p a = some (l,b) → Machine.Valid p l)
    (rest : Safe p u d) : Safe p u c := by
  induction path with
  | nil => exact rest
  | snoc before edge ih => exact ih (Machine.before edge (valid _ _ _ _ before edge) rest)

theorem direct (p : Schema.Program) (xs : List Int) :
    AllGoals (translate p xs) ↔ ∀ i c, Begins p i xs c → Direct p i xs c := by
  constructor
  · intro g i c pre
    have good := (iffStrong p xs).mp g i c pre
    obtain ⟨u,_,_,⟨n,path,_⟩,_,_,⟨_,rfl,post⟩,_⟩ := good.outcome
    exact ⟨⟨u,n,path,post⟩,fun m d l t path edge => (good.stepOK m d l t path edge).1⟩
  · intro h
    apply (obligations p xs).mpr
    intro i c pre
    obtain ⟨⟨u,n,path,post⟩,valid⟩ := h i c pre
    obtain ⟨m,finish⟩ := rewind path valid (u := u) ⟨0,.halted⟩
    exact ⟨u,m,finish,rfl,rfl,post⟩

theorem direct_iff (p : Schema.Program) (xs : List Int) :
    Makoto.S1.Correct (translate p xs) ↔ ∀ i c, Begins p i xs c → Direct p i xs c :=
  (exactness p xs).symm.trans (direct p xs)

theorem stuck (pre : Begins p i xs c) (path : Prefix p c n d)
    (work : d.stack.isEmpty = false) (fail : step p d = none) :
    ¬ Makoto.S1.Correct (translate p xs) := by
  intro h
  obtain ⟨g,r⟩ := (observe p xs i c d (.fault failure)).mpr ⟨⟨n,path⟩,work,fail,rfl⟩
  have no := (h.safe i c pre d (.fault failure) g r).2
  simp at no

theorem badResult (pre : Begins p i xs c) (path : Prefix p c n ⟨[],u⟩)
    (bad : ¬ Satisfies p i xs u (result p i ⟨[],u⟩)) :
    ¬ Makoto.S1.Correct (translate p xs) := by
  intro h
  have inv := ((safety h pre).cut _ _ path).1
  exact bad (finish inv rfl).2.2

theorem diverges (pre : Begins p i xs c) (inf : ∀ n, ∃ d, Prefix p c n d) :
    ¬ Makoto.S1.Correct (translate p xs) :=
  fun h => (safety h pre).finite inf

#print axioms direct
#print axioms direct_iff
#print axioms stuck
#print axioms badResult
#print axioms diverges
end Makoto.S1.CoreVC.Native.OpenCore
