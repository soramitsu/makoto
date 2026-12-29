import HostCellJoinedProgram

/-! A determined prefix fixes both the length of the path and the
    last live state whenever a terminal result is reached in it. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
set_option autoImplicit false

inductive Fixed {X : Type} (step : X → X → Prop) : Nat → X → X → Prop where
  | here (x : X) : Fixed step 0 x x
  | go {x y z : X} {n : Nat} (only : ∀ t, step x t ↔ t = y)
      (later : Fixed step n y z) : Fixed step (n+1) x z

variable {X : Type} {step : X → X → Prop} {w x y z : X} {n k : Nat}

theorem Fixed.append (h : Fixed step n w x) (tail : Fixed step k x y) :
    Fixed step (k+n) w y := by
  induction h with
  | here => exact tail
  | go next _ ih => exact .go next (ih tail)

theorem Fixed.path (h : Fixed step n w x) : Path step w n x := by
  induction h with
  | here => exact .here
  | go next _ ih => exact prepend ((next _).mpr rfl) ih

theorem Path.first (h : Path step w n x) :
    (n = 0 ∧ w = x) ∨ ∃ j t, n = j+1 ∧ step w t ∧ Path step t j x := by
  induction h with
  | here => exact .inl ⟨rfl,rfl⟩
  | more _ go ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨_,t,rfl,next,after⟩
    · exact ⟨_,_,rfl,go,.here⟩
    · exact ⟨_,t,rfl,next,.more after go⟩

theorem Fixed.last (h : Fixed step n w x)
    (only : ∀ t, step x t ↔ t = y) (stop : ∀ t, ¬step y t)
    (run : Path step w k z) (final : step z y) : k = n ∧ z = x := by
  induction h generalizing k with
  | here =>
    rcases run.first with ⟨rfl,rfl⟩|⟨_,t,_,next,after⟩
    · exact ⟨rfl,rfl⟩
    · cases (only _).mp next
      rcases after.first with ⟨_,rfl⟩|⟨_,_,_,go,_⟩
      · exact (stop _ final).elim
      · exact (stop _ go).elim
  | @go a b c m next later ih =>
    rcases run.first with ⟨_,rfl⟩|⟨_,t,rfl,go,after⟩
    · have eq := (next _).mp final
      subst b
      cases later with
      | here => exact (stop _ ((only _).mpr rfl)).elim
      | go move _ => exact (stop _ ((move _).mpr rfl)).elim
    · cases (next _).mp go
      obtain ⟨len,eq⟩ := ih only after
      exact ⟨congrArg Nat.succ len,eq⟩

#print axioms Fixed.last

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
