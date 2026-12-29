import HostCellEntryFuel

/-! The initial control rank is a complete search bound, even if no
    constructor exists. A successful handoff determines a least fuel.
    Below that point only the ordinary limit is possible. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open HostReserve.VC.Bound (grow extend effectMore threshold)
variable {extra : List Nat} {m : Nat}

def arrivesAt (p : Schema.Program) (a : HostBox.Request obs) (n : Nat) :=
  ∃ q, enter p (refuel a n) = some q

theorem cutoff :
    arrivesAt p a (threshold a.budget) ↔ ∃ n, arrivesAt p a n := by
  refine ⟨fun ok => ⟨_,ok⟩,?_⟩
  rintro ⟨n,q,hit⟩
  obtain ⟨f,c,t,h⟩ := open_iff.mp hit
  obtain ⟨ready,all⟩ := growEntry h
  rcases Nat.le_total n (threshold a.budget) with le | ge
  · exact ⟨_,all _ le⟩
  · rcases compared ready ge with same|⟨low,_⟩
    · rw [same] at hit
      obtain ⟨z,prior,_⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨z,prior⟩
    · omega

structure Least (p : Schema.Program) (a : HostBox.Request obs) (n : Nat)
    (q : Node obs) (f : Func) (c : Raw.Config Raw.Window) (t : Store) : Prop where
  first : Opening p (refuel a n) q f c t
  bounded : n ≤ threshold a.budget
  shorter : ∀ k, k < n → enter p (refuel a k) = none ∧
    ∃ i ticks, HostReserve.enter p (refuel a k) = .rejected .limit i ticks
  longer : ∀ m, n ≤ m →
    enter p (refuel a m) = some (supply (additional a f t n m) q) ∧
    Inventory (refuel a m) f t (supply (additional a f t n m) q).data

theorem least (somewhere : ∃ k, arrivesAt p a k) :
    ∃ n q f c t, Least p a n q f c t := by
  have short : ∀ m, arrivesAt p a m →
      ∃ n, n ≤ m ∧ arrivesAt p a n ∧ ∀ k, k < n → ¬arrivesAt p a k := by
    intro m
    induction m with
    | zero => exact fun h => ⟨0,by omega,h,by intros; omega⟩
    | succ m ih =>
      intro hit
      by_cases prior : arrivesAt p a m
      · obtain ⟨j,le,yes,no⟩ := ih prior
        exact ⟨j,by omega,yes,no⟩
      · refine ⟨m+1,by omega,hit,?_⟩
        rintro k lt ⟨q,ok⟩
        obtain ⟨_,_,_,h⟩ := open_iff.mp ok
        exact prior ⟨_,(growEntry h).2 _ (by omega)⟩
  obtain ⟨n,le,⟨q,ok⟩,before⟩ := short _ (cutoff.mpr somewhere)
  obtain ⟨f,c,t,h⟩ := open_iff.mp ok
  obtain ⟨ready,all⟩ := growEntry h
  refine ⟨n,q,f,c,t,h,le,?_,?_⟩
  · intro k lt
    rcases compared ready (Nat.le_of_lt lt) with eq|⟨_,none,limit⟩
    · rw [eq] at ok
      obtain ⟨v,early,_⟩ := Option.map_eq_some_iff.mp ok
      exact False.elim (before k lt ⟨v,early⟩)
    · exact ⟨none,limit⟩
  · intro m more
    have found := all m more
    obtain ⟨g,z,u,opened⟩ := open_iff.mp found
    cases Option.some.inj (opened.function.symm.trans ready.2.1)
    cases Option.some.inj (opened.prepared.symm.trans ready.2.2.2)
    exact ⟨found,opened.owners⟩

#print axioms cutoff
#print axioms least

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
