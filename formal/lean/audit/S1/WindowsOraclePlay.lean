import WindowsOraclePick

/-! The concrete scheduler keeps its seed. The allocation cursor
    advances by one exactly when the current task requests a spawn.
    Both the task order and consumed allocation bits are recorded. -/
namespace Makoto.S1.Cooperative.Network.Draws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

def prepend (i : Nat) (bit : Option Bool) (z : Leaf C V) : Leaf C V :=
  {z with order := i :: z.order, bits := bit.toList ++ z.bits}

/-- A non-spawn choice is independent of the next allocation bit. -/
theorem unchanged {cur : Raw.Cursor C} {p : Schema.Program} {s : System C V}
    {data : Inputs V} {d : Choice V} {a : Bool} (h : pick cur p s data a = some d)
    (skip : d.bit = none) (b : Bool) : pick cur p s data b = some d := by
  have ordinary := (drawCount (picked h).1).symm
  rw [skip] at ordinary
  unfold pick choices at h ⊢
  dsimp only at h ⊢
  rw [ordinary] at h ⊢
  split at h
  · contradiction
  rename_i clear
  rw [if_neg clear]
  cases script : data s.pool.current.id <;> rw [script] at h <;> try contradiction
  simpa [List.find?] using h

variable [DecidableEq V]

def play (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (c : Codes V) :
    Nat → Inputs V → System C V → (Nat → Bool) → Nat → Option (Leaf C V)
  | fuel,data,s,alloc,n =>
    match s.pool.stop with
    | .returned _ => some ⟨s,data,[],[]⟩
    | .live =>
      match fuel with
      | 0 => none
      | m+1 => do
        let d ← pick cur p s data (alloc n)
        let t := tick cur p b c s d.answer
        (play cur p b c m d.rest t alloc (n + d.bit.toList.length)).map
          (prepend s.pool.current.id d.bit)
    | _ => none

variable {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget} {c : Codes V}
    {fuel n : Nat} {data : Inputs V} {s : System C V} {alloc : Nat → Bool} {z : Leaf C V}

private theorem consBits {bs : List Bool}
    (more : bs = List.ofFn (fun i : Fin bs.length => alloc (n + 1 + i.val))) :
    alloc n :: bs =
      List.ofFn (fun i : Fin (alloc n :: bs).length => alloc (n + i.val)) := by
  rw [List.length_cons,List.ofFn_succ]
  refine congrArg (List.cons (alloc n)) (more.trans ?_)
  apply congrArg List.ofFn
  funext i
  change alloc (n + 1 + i.val) = alloc (n + (i.val + 1))
  rw [Nat.add_assoc,Nat.add_comm 1 i.val]

/-- Every recorded bit is taken in order from the supplied window of
    the oracle. The next unread index is n plus the bit count. -/
theorem play_reads (ok : play cur p b c fuel data s alloc n = some z) :
    z.bits = List.ofFn (fun i : Fin z.bits.length => alloc (n + i.val)) ∧
    z.bits.length ≤ z.order.length ∧ z.order.length ≤ fuel := by
  induction fuel generalizing data s n z with
  | zero =>
    rw [play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    all_goals cases Option.some.inj ok; exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ fuel ih =>
    rw [play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    case returned =>
      cases Option.some.inj ok
      exact ⟨rfl,Nat.le_refl _,Nat.zero_le _⟩
    case live =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨d,selected,child,ran,rfl⟩ := ok
      obtain ⟨read,count,bound⟩ := ih ran
      refine ⟨?_,?_,Nat.succ_le_succ bound⟩
      · cases bit : d.bit with
        | none =>
          rw [bit] at read
          exact read
        | some value =>
          rw [bit] at read
          cases (picked selected).2 value bit
          exact consBits read
      · cases d.bit with
        | none => exact Nat.le.step count
        | some _ => exact Nat.succ_le_succ count

/-- Replaying just the consumed bits in any other oracle window
    gives exactly the same leaf, including the unconsumed scripts. -/
theorem play_prefix (ok : play cur p b c fuel data s alloc n = some z)
    {other : Nat → Bool} {start : Nat}
    (agree : ∀ i, i < z.bits.length → alloc (n+i) = other (start+i)) :
    play cur p b c fuel data s other start = some z := by
  induction fuel generalizing data s n z start with
  | zero =>
    rw [play] at ok ⊢
    cases h : s.pool.stop <;> rw [h] at ok <;> exact ok
  | succ fuel ih =>
    rw [play] at ok ⊢
    cases h : s.pool.stop <;> rw [h] at ok <;> try exact ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok ⊢
    obtain ⟨d,selected,child,ran,rfl⟩ := ok
    have next : pick cur p s data (other start) = some d := by
      cases bit : d.bit with
      | none => exact unchanged selected bit _
      | some value =>
        have first : alloc n = other start := agree 0 (by simp [prepend,bit])
        rw [← first]
        exact selected
    refine ⟨d,next,child,ih ran ?_,rfl⟩
    intro i lt
    rw [Nat.add_assoc,Nat.add_assoc]
    exact agree _ (by simpa only [prepend,List.length_append] using Nat.add_lt_add_left lt d.bit.toList.length)

#print axioms unchanged
#print axioms play_prefix
#print axioms play_reads
end Makoto.S1.Cooperative.Network.Draws
