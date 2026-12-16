import ProvenancePlan

/-!
Ordering prevents grants that duplicate a live owner. Across calls a
stronger property holds. Each nonempty argument names a separate
allocation and growth uses the current call index. Removing an owner
never makes its name available to a later call.
-/
namespace NativeProof.ProvenanceFresh
open ProvenanceOwners (Owner payloads)
open ProvenanceOrder (Op Ordered batch)
open ProvenancePlan (plan compute Storage)
open ProvenanceGrowth (grants)
open TableReplay (Input Report)
open TableHistory (Supply)
open PayloadInput (pending args)
open PayloadPool (names)

def issued (ops : List Op) : List Owner :=
  ops.filterMap fun
    | .grant a => some a
    | .free _ => none

private theorem none_issued (ds : List Owner) : issued (ds.map Op.free) = [] := by
  unfold issued
  rw [List.filterMap_map, List.filterMap_eq_nil_iff]
  exact fun _ _ => rfl

private theorem batch_issued (gs ds : List Owner) (ops : List Op) :
    issued (batch gs ds ++ ops) = gs ++ issued ops := by
  have frees := none_issued ds
  unfold issued at frees ⊢
  rw [batch, List.filterMap_append, List.filterMap_append, frees, List.append_nil,
    List.filterMap_map]
  exact congrArg (· ++ issued ops) List.filterMap_some

variable {live : List Owner} {ops : List Op}

private theorem skip {pre : List Op} (ok : Ordered live (pre ++ ops)) :
    ∃ next, Ordered next ops := by
  induction pre generalizing live with
  | nil => exact ⟨live, ok⟩
  | cons e es ih =>
    cases e with
    | grant a => exact ih ok.2
    | free a =>
      obtain ⟨_, _, rest⟩ := ok
      exact ih rest

private theorem together {gs : List Owner} (ok : Ordered live (gs.map Op.grant ++ ops)) :
    gs.Nodup ∧ ∀ a ∈ gs, a ∉ live := by
  induction gs generalizing live with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨unique, separate⟩ := ih ok.2
    refine ⟨List.nodup_cons.mpr ⟨fun hit => separate g hit (List.mem_cons_self ..), unique⟩, ?_⟩
    intro a ha mem
    rcases List.mem_cons.mp ha with rfl | hit
    · exact ok.1 mem
    · exact separate a hit (List.mem_cons_of_mem _ mem)

private def available (ns : List Nat) (n : Nat) : Owner → Prop
  | .payload p => p ∈ ns
  | .bucket p _ => n ≤ p

private theorem allocated {n : Nat} {r : Report} {a : Owner} (hit : a ∈ grants n r) :
    ∃ size, a = .bucket n size := by
  unfold grants at hit
  split at hit
  · contradiction
  obtain ⟨size, _, eq⟩ := List.mem_map.mp hit
  exact ⟨size, eq.symm⟩

variable {supply : Supply} {n : Nat} {xs : List Input}

private theorem sequence {t : HistoryTable.TableState} {cs : PayloadPredict.Chains}
    {bs : Storage} {rs : List Report} (planned : plan supply n t cs bs xs rs = some ops)
    (order : Ordered live ops) (unique : (names (pending supply n xs)).Nodup) :
    (issued ops).Nodup ∧ ∀ a ∈ issued ops, available (names (pending supply n xs)) n a := by
  induction xs generalizing n t cs bs rs ops live with
  | nil =>
    cases rs with
    | cons => simp [plan] at planned
    | nil =>
      cases Option.some.inj planned
      simp [none_issued]
  | cons x xs ih =>
    cases rs with
    | nil => simp [plan] at planned
    | cons r rs =>
      simp only [plan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at planned
      obtain ⟨tail, rest, rfl⟩ := planned
      obtain ⟨next, ok⟩ := skip order
      rw [batch, List.append_assoc] at order
      have first := (together order).1
      rw [pending, names, List.filterMap_append] at unique ⊢
      obtain ⟨_, later, disjoint⟩ := List.nodup_append.mp unique
      obtain ⟨distinct, region⟩ := ih rest ok later
      rw [batch_issued]
      refine ⟨List.nodup_append.mpr ⟨first, distinct, ?_⟩, ?_⟩
      · intro a ha b hb eq
        subst b
        have inside := region _ hb
        rcases List.mem_append.mp ha with arg | grew
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp arg
          exact disjoint p hp p inside rfl
        · obtain ⟨size, rfl⟩ := allocated grew
          exact (Nat.not_succ_le_self n) inside
      · intro a ha
        rcases List.mem_append.mp ha with now | late
        · rcases List.mem_append.mp now with arg | grew
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp arg
            exact List.mem_append_left _ hp
          · obtain ⟨size, rfl⟩ := allocated grew
            exact Nat.le_refl _
        · have inside := region _ late
          cases a with
          | payload p => exact List.mem_append_right _ inside
          | bucket p size => exact Nat.le_trans (Nat.le_succ _) inside

theorem fresh (planned : compute supply n xs = some ops) (order : Ordered [] ops)
    (unique : (names (pending supply n xs)).Nodup) : (issued ops).Nodup := by
  obtain ⟨rs, _, built⟩ := Option.bind_eq_some_iff.mp planned
  exact (sequence built order unique).1

run_cmd checkNativeProofAxioms ``fresh

end NativeProof.ProvenanceFresh
