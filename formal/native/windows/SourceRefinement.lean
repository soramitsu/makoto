import CoreSource
import CoreRefinement

namespace Windows.Source

theorem execute_extends (p : Program) {m n : Nat} (le : m ≤ n)
    (body : List Stmt) (f : Frame) (w : World) :
    ExtendsResult (execute p m body f w) (execute p n body f w) := by
  induction m generalizing n body f w with
  | zero => exact ExtendsResult.none _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have smaller := Nat.le_of_succ_le_succ le
      cases body with
      | nil => exact ExtendsResult.none _
      | cons s rest =>
        cases s <;> simp only [execute]
        case ret => exact .refl _
        case bind | check | store =>
          exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => ih smaller _ _ _
        case read =>
          exact .bind (.refl _) fun _ => ih smaller _ _ _
        case branch =>
          refine .bind (.refl _) ?_
          intro v
          cases v <;> first | exact .refl _ | exact ih smaller _ _ _
        case switch =>
          refine .bind (.refl _) ?_
          intro v
          cases v <;> try exact .refl _
          rename_i value
          cases value with
          | none => exact ih smaller _ _ _
          | some b => exact .bind (.refl _) fun _ => ih smaller _ _ _
        case call =>
          refine .bind (.refl _) fun _ => .bind (.refl _) fun _ => ?_
          refine .bind (.refl _) fun _ => .bind (ih smaller _ _ _) fun _ => ?_
          exact .bind (.refl _) fun _ => ih smaller _ _ _

theorem evaluate_extends (p : Program) (input : List (Fin 256)) {m n : Nat} (le : m ≤ n) :
    ExtendsResult (evaluate p input m) (evaluate p input n) := by
  unfold evaluate
  exact ExtendsResult.bind (.refl _) fun _ => execute_extends p le _ _ _

def Returns (p : Program) (input : List (Fin 256)) (status : Nat) (final : World) : Prop :=
  ∃ fuel, evaluate p input fuel = some (status, final)

theorem Returns.unique {p : Program} {input : List (Fin 256)} {status status' : Nat}
    {final final' : World} (a : Returns p input status final) (b : Returns p input status' final') :
    status = status' ∧ final = final' := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  exact Prod.mk.inj (ExtendsResult.unique (run := fun n => evaluate p input n)
    (fun le => evaluate_extends p input le) hm hn)

-- Count attempts, not just bytes. An explicit EOF increments the read
-- count and leaves an empty stream unchanged. No other step may consume
-- a byte. The heap is intentionally absent from this relation.
def Consumes (w final : World) : Prop :=
  ∃ n, final.reads = w.reads + n ∧ final.input = w.input.drop n

private theorem Consumes.trans {a b c : World}
    (ab : Consumes a b) (bc : Consumes b c) : Consumes a c := by
  obtain ⟨m, rm, im⟩ := ab
  obtain ⟨n, rn, in'⟩ := bc
  exact ⟨m + n, by rw [rn, rm, Nat.add_assoc], by rw [in', im, List.drop_drop]⟩

theorem execute_consumes (p : Program) (fuel : Nat) (body : List Stmt) (f : Frame) (w : World) :
    OnSuccess (fun r => Consumes w r.2) (execute p fuel body f w) := by
  induction fuel generalizing body f w with
  | zero => exact .none
  | succ fuel ih =>
    cases body with
    | nil => exact .none
    | cons s rest =>
      cases s <;> simp only [execute]
      case ret => exact .bind fun _ => .pure ⟨0, rfl, rfl⟩
      case bind | check | store => exact .bind fun _ => .bind fun _ => ih _ _ _
      case read =>
        refine .bind fun _ => .imp (ih _ _ _) ?_
        intro r tail
        exact Consumes.trans ⟨1, rfl, by cases w.input <;> rfl⟩ tail
      case branch =>
        refine .bind ?_
        intro v
        cases v <;> first | exact .none | exact ih _ _ _
      case switch =>
        refine .bind ?_
        intro v
        cases v <;> try exact .none
        rename_i value
        cases value with
        | none => exact ih _ _ _
        | some b => exact .bind fun _ => ih _ _ _
      case call =>
        refine .bind fun _ => .bind fun _ => .bind fun _ => .bind_of (ih _ _ _) ?_
        intro result callee
        exact .bind fun _ => .imp (ih _ _ _) fun _ caller => callee.trans caller

theorem Returns.remaining {p : Program} {input : List (Fin 256)} {status : Nat} {final : World}
    (h : Returns p input status final) : final.input = input.drop final.reads := by
  obtain ⟨fuel, done⟩ := h
  obtain ⟨fn, _, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨n, count, remaining⟩ :=
    execute_consumes p fuel fn.body (List.replicate fn.localCount none) ⟨input, [], 0⟩ done
  change final.reads = 0 + n at count
  rw [count, Nat.zero_add]
  exact remaining

-- An execution on the shortest tape extends to every longer prefix of
-- the scenario. No earlier prefix can produce even a different observation.
theorem ExactPrefix.checks_iff {file : Option Image} {cfg : Scenario} {reads : Nat}
    {goal : Observation} (h : ExactPrefix file cfg reads goal) (k : Nat) (obs : Observation) :
    Checks file {cfg with input := cfg.input.take k} obs ↔ reads ≤ k ∧ obs = goal := by
  constructor
  · intro done
    have le : reads ≤ k := Nat.le_of_not_lt fun lt => h.necessary k lt obs done
    have full := done.append (cfg.input.drop k)
    simp only [List.take_append_drop] at full
    exact ⟨le, full.unique h.full⟩
  · rintro ⟨le, rfl⟩
    have sufficient := h.sufficient.append ((cfg.input.take k).drop reads)
    have same : (cfg.input.take k).take reads = cfg.input.take reads := by
      rw [List.take_take, Nat.min_eq_left le]
    rw [← same, List.take_append_drop] at sufficient
    exact sufficient

structure RefinesEntry (p : Program) (file : Option Image) (input : List (Fin 256))
    (cfg : Scenario) (reads : Nat) : Prop where
  checked : Agrees p file input cfg reads
  stable : ∀ fuel, 128 ≤ fuel → evaluate p input fuel = evaluate p input
  sound : ∀ status final, Returns p input status final →
    final = ⟨input.drop reads, [], reads⟩ ∧ ExactPrefix file cfg reads ⟨[], status, [], []⟩
  prefixes : ∀ k obs, Checks file {cfg with input := cfg.input.take k} obs ↔
    reads ≤ k ∧ ∃ status, Returns p input status ⟨input.drop reads, [], reads⟩ ∧
      obs = ⟨[], status, [], []⟩

theorem Agrees.refinement {p : Program} {file : Option Image} {input : List (Fin 256)}
    {cfg : Scenario} {reads : Nat} (h : Agrees p file input cfg reads) :
    RefinesEntry p file input cfg reads := by
  have checked := h
  obtain ⟨status, run, linked⟩ := h
  have original : Returns p input status ⟨input.drop reads, [], reads⟩ := ⟨128, run⟩
  refine ⟨checked, ?_, ?_, ?_⟩
  · intro fuel le
    exact (evaluate_extends p input le run).trans run.symm
  · intro other final finish
    obtain ⟨rfl, rfl⟩ := original.unique finish
    exact ⟨rfl, linked⟩
  · intro k obs
    rw [linked.checks_iff]
    constructor
    · exact fun ⟨le, eq⟩ => ⟨le, status, original, eq⟩
    · rintro ⟨le, other, finish, eq⟩
      obtain rfl := (original.unique finish).1
      exact ⟨le, eq⟩

-- Both images can target different ISAs. If they implement the same
-- decoded entry, every normal tape prefix has the same observations.
theorem RefinesEntry.same_prefixes {p : Program} {left right : Option Image}
    {input : List (Fin 256)} {cfg : Scenario} {reads : Nat}
    (a : RefinesEntry p left input cfg reads) (b : RefinesEntry p right input cfg reads)
    (k : Nat) (obs : Observation) :
    Checks left {cfg with input := cfg.input.take k} obs ↔
    Checks right {cfg with input := cfg.input.take k} obs :=
  (a.prefixes k obs).trans (b.prefixes k obs).symm

end Windows.Source
