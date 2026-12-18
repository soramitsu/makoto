import CoreBytes
import DecodeSource
import CoreRefinement

namespace Windows.Source

theorem execute_extends (p : Program) {m n : Nat} (le : m ≤ n)
    (body : List Stmt) (f : Frame) (w : World) :
    ExtendsResult (execute p m body f w) (execute p n body f w) := by
  induction m generalizing n body f w with
  | zero => exact ExtendsResult.none _
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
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

-- Keep all bytes up to a fixed absolute read count, replacing everything
-- beyond it. A read after EOF counts as an attempt, so the bound must fit
-- in the available tape before we can change its tail.
private def replaceAfter (bound : Nat) (tail : List (Fin 256)) (w : World) : World :=
  {w with input := w.input.take (bound - w.reads) ++ tail}

private def ReplayTo (bound : Nat) (tail : List (Fin 256))
    (old new : Option (Nat × World)) : Prop :=
  ∀ ⦃r⦄, old = some r → r.2.reads ≤ bound →
    new = some (r.1, replaceAfter bound tail r.2)

private theorem ReplayTo.bind {α : Type} {bound : Nat} {tail : List (Fin 256)}
    {v : Option α} {f g : α → Option (Nat × World)}
    (step : ∀ x, ReplayTo bound tail (f x) (g x)) :
    ReplayTo bound tail (v >>= f) (v >>= g) := by
  intro r ok le
  obtain ⟨x, hx, done⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨x, hx, step x done le⟩

private theorem ReplayTo.none {bound : Nat} {tail : List (Fin 256)}
    {y : Option (Nat × World)} : ReplayTo bound tail none y := by
  intro _ eq
  contradiction

private theorem execute_replay (p : Program) (bound : Nat) (tail : List (Fin 256))
    (fuel : Nat) (body : List Stmt) (f : Frame) (w : World)
    (available : bound ≤ w.reads + w.input.length) :
    ReplayTo bound tail (execute p fuel body f w)
      (execute p fuel body f (replaceAfter bound tail w)) := by
  induction fuel generalizing body f w with
  | zero => exact .none
  | succ fuel ih =>
    cases body with
    | nil => exact .none
    | cons s rest =>
      cases s <;> simp only [execute]
      case ret =>
        refine .bind fun _ => ?_
        intro r done _
        cases done
        rfl
      case bind | check | store =>
        exact .bind fun _ => .bind fun _ => ih _ _ _ available
      case read =>
        by_cases before : w.reads < bound
        · obtain ⟨bytes, heap, reads⟩ := w
          change reads < bound at before
          change bound ≤ reads + bytes.length at available
          cases bytes with
          | nil => exact False.elim (Nat.not_le_of_lt before (by simpa using available))
          | cons byte bytes =>
            have sub : bound - reads = (bound - (reads + 1)) + 1 := by omega
            simp only [replaceAfter, sub, List.take_succ_cons, List.cons_append,
              List.head?_cons, List.tail_cons]
            exact .bind fun _ => ih _ _ ⟨bytes, heap, reads + 1⟩ (by
              simp only [List.length_cons] at available
              change bound ≤ reads + 1 + bytes.length
              omega)
        · intro r done le
          obtain ⟨next, _, ok⟩ := Option.bind_eq_some_iff.mp done
          obtain ⟨i, count, _⟩ := execute_consumes p fuel rest next _ ok
          change r.2.reads = w.reads + 1 + i at count
          exact False.elim (before (Nat.lt_of_succ_le
            (Nat.le_trans (Nat.le_add_right _ _) (count ▸ le))))
      case branch =>
        refine .bind ?_
        intro v
        cases v <;> first | exact .none | exact ih _ _ _ available
      case switch =>
        refine .bind ?_
        intro v
        cases v <;> try exact .none
        rename_i value
        cases value with
        | none => exact ih _ _ _ available
        | some b => exact .bind fun _ => ih _ _ _ available
      case call =>
        -- The continuation cannot undo reads. Thus the callee also finishes
        -- within the bound and its returned heap can be restored unchanged.
        refine .bind fun fn => .bind fun args => .bind fun _ => ?_
        intro r done le
        obtain ⟨⟨v, after⟩, called, next⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨frame, assigned, resumed⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨n, nr, ni⟩ := execute_consumes p fuel _ _ _ called
        obtain ⟨m, mr, _⟩ := execute_consumes p fuel _ _ _ resumed
        change after.reads = w.reads + n at nr
        change after.input = w.input.drop n at ni
        change r.2.reads = after.reads + m at mr
        have fit : bound ≤ after.reads + after.input.length := by
          rw [ni, List.length_drop]
          omega
        have child := ih _ _ {w with heap := args.2} available called (by
          change after.reads ≤ bound
          omega)
        exact Option.bind_eq_some_iff.mpr ⟨_, child,
          Option.bind_eq_some_iff.mpr ⟨frame, assigned,
            ih _ _ {after with heap := after.heap.take w.heap.length} fit resumed le⟩⟩

theorem evaluate_replace_unread {p : Program} {fuel : Nat} {input : List (Fin 256)}
    {status : Nat} {final : World} (done : evaluate p input fuel = some (status, final))
    (available : final.reads ≤ input.length) (tail : List (Fin 256)) :
    evaluate p (input.take final.reads ++ tail) fuel = some (status, {final with input := tail}) := by
  obtain ⟨fn, found, ran⟩ := Option.bind_eq_some_iff.mp done
  have replay := execute_replay p final.reads tail fuel fn.body (List.replicate fn.localCount none)
    ⟨input, [], 0⟩ (by simpa using available) ran (Nat.le_refl _)
  simp only [replaceAfter, Nat.sub_zero, Nat.sub_self, List.take_zero, List.nil_append] at replay
  exact Option.bind_eq_some_iff.mpr ⟨fn, found, replay⟩

theorem Returns.replace_unread {p : Program} {input : List (Fin 256)} {status : Nat} {final : World}
    (done : Returns p input status final) (available : final.reads ≤ input.length)
    (tail : List (Fin 256)) :
    Returns p (input.take final.reads ++ tail) status {final with input := tail} := by
  obtain ⟨fuel, ran⟩ := done
  exact ⟨fuel, evaluate_replace_unread ran available tail⟩

-- The same consumed prefix can be replayed with independent unread
-- suffixes on both sides of the refinement. Preserve the exact shortest
-- input requirement, including nontermination on every shorter tape.
theorem RefinesEntry.replace_unread {p : Program} {file : Option Image}
    {input : List (Fin 256)} {cfg : Scenario} {reads : Nat}
    (entry : RefinesEntry p file input cfg reads) (available : reads ≤ input.length)
    (bytes : List (Fin 256)) (events : List Input) :
    RefinesEntry p file (input.take reads ++ bytes)
      {cfg with input := cfg.input.take reads ++ events} reads := by
  obtain ⟨status, ran, linked⟩ := entry.checked
  have same (k : Nat) (le : k ≤ reads) :
      (cfg.input.take reads ++ events).take k = cfg.input.take k := by
    rw [List.take_append_of_le_length (by rwa [List.length_take_of_le linked.available]),
      List.take_take, Nat.min_eq_left le]
  apply Agrees.refinement
  refine ⟨status, ?_, linked.sufficient.append events, ?_, ?_, ?_⟩
  · have drop : (input.take reads ++ bytes).drop reads = bytes := by
      simpa only [List.length_take_of_le available] using
        (List.drop_left (l₁ := input.take reads) (l₂ := bytes))
    rw [drop]
    exact evaluate_replace_unread ran available bytes
  · simp only [List.length_append, List.length_take_of_le linked.available]
    omega
  · simp only [same reads (Nat.le_refl _)]
    exact linked.sufficient
  · intro k lt obs
    simp only [same k (Nat.le_of_lt lt)]
    exact linked.necessary k lt obs

-- Validation refers to the entire original byte string, with no particular
-- JSON witness, chosen program term or source fuel in the conclusions.
structure Validated (raw : CoreBytes.Bytes) (file : Option Image)
    (feed : List (Fin 256) → Scenario) (reads : Nat) : Prop where
  admitted : ∃ p, CoreBytes.Projected raw decode p
  correct : ∀ p, CoreBytes.Projected raw decode p → ∀ input,
    RefinesEntry p file input (feed input) reads
  traces : ∀ input k obs, Checks file {(feed input) with input := (feed input).input.take k} obs ↔
    ∃ p status final, CoreBytes.Projected raw decode p ∧ Returns p input status final ∧
      final.reads ≤ k ∧ obs = ⟨[],status,[],[]⟩

theorem validate {raw : CoreBytes.Bytes} {file : Option Image}
    {feed : List (Fin 256) → Scenario} {reads depth : Nat}
    (release : ∃ j p, CoreBytes.encode depth j = some raw ∧ decode j = some p ∧
      ∀ input, RefinesEntry p file input (feed input) reads) :
    Validated raw file feed reads := by
  obtain ⟨j,p,encoded,decoded,entry⟩ := release
  have model : CoreBytes.Projected raw decode p := ⟨depth,j,encoded,decoded⟩
  refine ⟨⟨p,model⟩, ?_, ?_⟩
  · intro q h
    cases model.unique h
    exact entry
  · intro input k obs
    rw [(entry input).prefixes]
    constructor
    · rintro ⟨le,status,done,e⟩
      exact ⟨p,status,_,model,done,le,e⟩
    · rintro ⟨q,status,final,h,done,le,e⟩
      cases model.unique h
      obtain ⟨rfl,_⟩ := (entry input).sound status final done
      exact ⟨le,status,done,e⟩

-- Supply a fixed EOF suffix after the caller's finite byte string. A
-- validator only needs to cover strings through the exact read count.
def feedBytes (suffix : List Input) (xs : List (Fin 256)) : Scenario :=
  {input := xs.map (fun b => .byte b.val) ++ suffix}

theorem validatePrefixes {raw : CoreBytes.Bytes} {file : Option Image} {depth reads : Nat}
    {tree : NativeProof.CoreJson.J} {p : Program} {suffix : List Input}
    (encoded : CoreBytes.encode depth tree = some raw) (decoded : decode tree = some p)
    (tested : ∀ xs : List (Fin 256), xs.length ≤ reads →
      Agrees p file xs (feedBytes suffix xs) reads) :
    Validated raw file (feedBytes suffix) reads := by
  refine validate (depth := depth) ⟨tree,p,encoded,decoded,?_⟩
  intro input
  by_cases short : input.length ≤ reads
  · exact (tested input short).refinement
  have size := List.length_take_of_le (show reads ≤ input.length by omega)
  have sample := (tested (input.take reads) (by omega)).refinement
  have longer := sample.replace_unread (by omega) (input.drop reads)
    (feedBytes suffix (input.drop reads)).input
  have full : (feedBytes suffix (input.take reads)).input.take reads =
      (input.take reads).map (fun b => Input.byte b.val) := by
    simp only [feedBytes]
    rw [List.take_append_of_le_length (by simp only [List.length_map, size, Nat.le_refl]), List.take_of_length_le (by simp only [List.length_map, size, Nat.le_refl])]
  rw [List.take_of_length_le (Nat.le_of_eq size), List.take_append_drop, full] at longer
  simp only [feedBytes, ← List.append_assoc, ← List.map_append, List.take_append_drop] at longer
  exact longer

private def everyPrefix : Nat → (List (Fin 256) → Bool) → Bool
  | 0, test => test []
  | n+1, test => test [] &&
      (List.finRange 256).all (fun b => everyPrefix n (fun xs => test (b :: xs)))

private theorem everyPrefix_sound {n : Nat} {test : List (Fin 256) → Bool}
    (ok : everyPrefix n test = true) :
    ∀ xs : List (Fin 256), xs.length ≤ n → test xs = true := by
  induction n generalizing test with
  | zero =>
    intro xs short
    have empty : xs = [] := by simpa using short
    subst xs
    exact ok
  | succ n ih =>
    simp only [everyPrefix, Bool.and_eq_true, List.all_eq_true] at ok
    rintro (_ | ⟨b, xs⟩) short
    · exact ok.1
    · exact ih (ok.2 b (by simp)) xs (Nat.le_of_succ_le_succ short)

-- Two successful traces that differ only at the last event and give
-- different observations certify that every shorter tape blocks. A timeout
-- in the bounded PE interpreter cannot count as a proof of blocking.
private def checkTrace (file : Option Image) (events : List Input) (goal : Observation) :
    Nat → Bool
  | 0 => decide (observe file {} = some goal)
  | n+1 =>
    match events.drop n with
    | [] => false
    | event :: _ =>
      decide (observe file {input := events.take n ++ [event]} = some goal) &&
      (observe file {input := events.take n ++ [.error 5]}).any (fun other => decide (goal ≠ other))

private theorem checkTrace_sound {file : Option Image} {events : List Input}
    {goal : Observation} {reads : Nat} (ok : checkTrace file events goal reads = true) :
    ExactPrefix file {input := events} reads goal := by
  cases reads with
  | zero => exact ExactPrefix.empty events (checks_of_observe (of_decide_eq_true ok))
  | succ n =>
    have parts := List.take_append_drop n events
    cases rest : events.drop n with
    | nil => simp [checkTrace, rest] at ok
    | cons event tail =>
      have le : n ≤ events.length := by
        have size := congrArg List.length rest
        rw [List.length_drop, List.length_cons] at size
        omega
      rw [rest] at parts
      simp only [checkTrace, rest, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
      obtain ⟨ran, other, alt, different⟩ := ok
      have proof := ExactPrefix.last (events.take n) event (.error 5) tail
        (checks_of_observe ran) (checks_of_observe alt) different
      rwa [parts, List.length_take_of_le le] at proof

-- Executable translation validation for any fixed read count. The cost of
-- exhaustive checking grows with that count. A symbolic prefix proof can
-- use validatePrefixes directly instead of enumerating the same cases.
def checkTranslation (raw : CoreBytes.Bytes) (file : Option Image) (depth : Nat)
    (tree : NativeProof.CoreJson.J) (suffix : List Input) (reads : Nat) : Bool :=
  decide (CoreBytes.encode depth tree = some raw) &&
  (decode tree).any fun p => everyPrefix reads fun xs =>
    (evaluate p xs).any fun result =>
      decide (result.2.input = xs.drop reads ∧ result.2.heap = [] ∧ result.2.reads = reads) &&
      checkTrace file (feedBytes suffix xs).input ⟨[],result.1,[],[]⟩ reads

theorem checkTranslation_sound {raw : CoreBytes.Bytes} {file : Option Image} {depth reads : Nat}
    {tree : NativeProof.CoreJson.J} {suffix : List Input}
    (ok : checkTranslation raw file depth tree suffix reads = true) :
    Validated raw file (feedBytes suffix) reads := by
  simp only [checkTranslation, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at ok
  obtain ⟨encoded, p, decoded, tests⟩ := ok
  apply validatePrefixes encoded decoded
  intro xs short
  have sample := everyPrefix_sound tests xs short
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at sample
  obtain ⟨⟨status, ⟨bytes, heap, count⟩⟩, ran, ⟨rfl, rfl, h⟩, trace⟩ := sample
  change count = reads at h
  subst count
  exact ⟨status, ran, checkTrace_sound trace⟩

-- The attempted read count is fixed even if the two replay environments
-- encode the source inputs differently.
theorem Validated.same_reads {raw : CoreBytes.Bytes}
    {left right : Option Image} {feed feed' : List (Fin 256) → Scenario} {m n : Nat}
    (a : Validated raw left feed m) (b : Validated raw right feed' n) : m = n := by
  obtain ⟨p, admitted⟩ := a.admitted
  obtain ⟨status, ran, _⟩ := (a.correct p admitted []).checked
  have done : Returns p [] status ⟨[].drop m, [], m⟩ := ⟨128, ran⟩
  exact congrArg World.reads ((b.correct p admitted []).sound _ _ done).1

-- Only the released Core bytes and the event encoding need to agree.
-- The programs, number of reads and instruction sets can be inferred
-- independently by the two validators.
theorem Validated.same_prefixes {raw : CoreBytes.Bytes}
    {left right : Option Image} {feed : List (Fin 256) → Scenario} {m n : Nat}
    (a : Validated raw left feed m) (b : Validated raw right feed n)
    (input : List (Fin 256)) (k : Nat) (obs : Observation) :
    Checks left {(feed input) with input := (feed input).input.take k} obs ↔
    Checks right {(feed input) with input := (feed input).input.take k} obs :=
  (a.traces input k obs).trans (b.traces input k obs).symm

end Windows.Source
