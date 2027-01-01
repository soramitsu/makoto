import CooperativeNetwork

/-! Enumerate one scheduler decision, forgetting the random seed. Ready
    workers admit one branch each. With no ready workers the scheduler
    uses the earliest timer, including its tie break, or reports deadlock.
    A held lock preempts all these choices with an invalid switch. -/
namespace Makoto.S1.Cooperative.Network.Explore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {V : Type}

def reset (s : Pool V) : Pool V := {s with seed := 0}

private def resolve (c : Codes V) (s : Pool V) : Option (Pick Unit V) → Pool V
  | none => {s with seed := 0, stop := .deadlock}
  | some p =>
    let t := if p.expiry.isSome then expire c p.task else p.task
    record {s with seed := 0, current := {t.status with wake := none},
                   rest := parked s.rest p, now := clock s.now p} t.status.wake

private def outcome (c : Codes V) (s : Pool V) := resolve c (reset s)

def schedules (c : Codes V) (s : Pool V) : List (Pool V) :=
  if !s.locks.isEmpty then [invalid (reset s)] else
  match s.rest.filter ready with
  | [] => [outcome c s ((minimum (timed s.rest)).map (fun (d,t) => ⟨t,0,some d⟩))]
  | t::ts => (t::ts).map (fun a => outcome c s (some ⟨a,0,none⟩))

private theorem picked (c : Codes V) (s : Pool V) (clear : (!s.locks.isEmpty) ≠ true) :
    reset (schedule c s) = outcome c s (pick s.seed s.rest) := by
  rw [schedule,if_neg clear]
  cases pick s.seed s.rest with
  | none => rfl
  | some p =>
    let t := if p.expiry.isSome then expire c p.task else p.task
    change reset (record _ t.status.wake) = record _ t.status.wake
    cases t.status.wake <;> rfl

private theorem drawn (c : Codes V) (s : Pool V) (a b : Thread Unit V) (rest : Queue Unit V)
    (z : Seed × Seed) :
    let all := a::b::rest
    let i := z.2.toNat % all.length
    outcome c s (some ⟨all[i]'(Nat.mod_lt _ (Nat.succ_pos _)),z.1,none⟩) ∈
      all.map (fun t => outcome c s (some ⟨t,0,none⟩)) := by
  have mem := List.getElem_mem (l := a::b::rest)
    (n := z.2.toNat % (a::b::rest).length) (Nat.mod_lt _ (Nat.succ_pos _))
  exact List.mem_map_of_mem (f := fun t => outcome c s (some ⟨t,0,none⟩)) mem

theorem schedule_mem (c : Codes V) (s : Pool V) :
    reset (schedule c s) ∈ schedules c (reset s) := by
  change reset (schedule c s) ∈ schedules c s
  unfold schedules
  by_cases held : (!s.locks.isEmpty) = true
  · rw [if_pos held,schedule,if_pos held]
    exact .head _
  rw [if_neg held,picked c s held]
  unfold pick
  cases s.rest.filter ready with
  | nil =>
    cases minimum (timed s.rest) with
    | none => exact .head _
    | some pair =>
      obtain ⟨d,t⟩ := pair
      exact .head _
  | cons a ts =>
    cases ts with
    | nil => exact .head _
    | cons b rest =>
      exact drawn c s a b rest (draw s.seed)

private theorem pair (c : Codes V) (s : Pool V) (a b : Thread Unit V)
    (z : Seed × Seed) (i : Nat) (which : z.2.toNat % 2 = i) (ok : i < 2) :
    let k := z.2.toNat % 2
    outcome c s (some ⟨[a,b][k]'(Nat.mod_lt _ (Nat.succ_pos _)),z.1,none⟩) =
      outcome c s (some ⟨[a,b][i]'ok,0,none⟩) := by
  subst i
  rfl

/-- Two explicit seeds cover every step with at most two runnable workers.
    The witness is local to one scheduling decision. -/
theorem schedule_realized {c : Codes V} {s out : Pool V}
    (few : (s.rest.filter ready).length ≤ 2) (mem : out ∈ schedules c s) :
    ∃ seed : Seed, reset (schedule c {s with seed}) = out := by
  unfold schedules at mem
  by_cases held : (!s.locks.isEmpty) = true
  · rw [if_pos held] at mem
    refine ⟨s.seed,?_⟩
    change reset (schedule c s) = out
    rw [schedule,if_pos held]
    exact (List.mem_singleton.mp mem).symm
  rw [if_neg held] at mem
  have pickedAt (seed : Seed) :
      reset (schedule c {s with seed}) = outcome c s (pick seed s.rest) :=
    picked c _ held
  cases eq : s.rest.filter ready with
  | nil =>
    rw [eq] at mem
    refine ⟨0,?_⟩
    rw [pickedAt,pick,eq]
    exact (List.mem_singleton.mp mem).symm
  | cons a ts =>
    cases ts with
    | nil =>
      rw [eq] at mem
      refine ⟨0,?_⟩
      rw [pickedAt,pick,eq]
      exact (List.mem_singleton.mp mem).symm
    | cons b tail =>
      cases tail with
      | cons t rest =>
        rw [eq] at few
        exact False.elim (Nat.not_le_of_lt (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.zero_le rest.length)))) few)
      | nil =>
        rw [eq] at mem
        change out ∈ [outcome c s (some ⟨a,0,none⟩),outcome c s (some ⟨b,0,none⟩)] at mem
        rcases List.mem_cons.mp mem with left | right
        · refine ⟨2,?_⟩
          rw [pickedAt,pick,eq,left]
          exact pair c s a b (draw 2) 0 (by decide) (by decide)
        · refine ⟨0,?_⟩
          rw [pickedAt,pick,eq,List.mem_singleton.mp right]
          exact pair c s a b (draw 0) 1 (by decide) (by decide)

#print axioms schedule_realized
#print axioms schedule_mem
end Makoto.S1.Cooperative.Network.Explore
