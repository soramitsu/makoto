import WindowsScheduleTree

/-! Each decision takes the head of the running task's tape. Filtering
    the execution by task recovers the consumed prefix in order, even
    across intervening switches. Untouched tapes remain unchanged. -/
namespace Makoto.S1.Cooperative.Network.Explore
set_option autoImplicit false

inductive Reads {V : Type} : Tapes V → List Nat → List (Answer V) → Tapes V → Prop where
  | nil (data) : Reads data [] [] data
  | cons {data rest i a ids xs} : (data i).head? = some a →
      Reads (consume data i) ids xs rest → Reads data (i::ids) (a::xs) rest

variable {V : Type}

def stream (ids : List Nat) (xs : List (Answer V)) (i : Nat) : List (Answer V) :=
  ((ids.zip xs).filter fun pair => pair.1 == i).map Prod.snd

theorem Reads.reconstruct {data rest : Tapes V} {ids : List Nat} {xs : List (Answer V)}
    (h : Reads data ids xs rest) :
    ids.length = xs.length ∧ ∀ i, stream ids xs i ++ rest i = data i := by
  induction h with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | @cons data rest i a ids xs head _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    intro j
    have tail := ih.2 j
    by_cases eq : i = j
    · subst j
      obtain ⟨ys,current⟩ := List.head?_eq_some_iff.mp head
      simpa [stream,consume,current] using tail
    · simpa [stream,consume,eq,Ne.symm eq] using tail

#print axioms Reads.reconstruct
end Makoto.S1.Cooperative.Network.Explore
