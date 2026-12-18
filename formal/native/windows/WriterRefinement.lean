import CoreBytes
import DecodeWriter
import CoreRefinement

namespace Windows.Writer

theorem execute_extends (p : Program) {m n : Nat} (le : m ≤ n)
    (body : List Stmt) (f : Frame) (w : List Nat) :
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
        case bind | check | print =>
          exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => ih smaller _ _ _
        case assign =>
          exact .bind (.refl _) fun _ => ih smaller _ _ _
        case bytes | loop => exact ih smaller _ _ _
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
        case call dst callee args =>
          refine .bind (.refl _) fun _ => .bind (.refl _) fun _ => ?_
          refine .bind (.refl _) fun _ => .bind (ih smaller _ _ _) fun _ => ?_
          refine .bind (.refl _) fun _ => ?_
          cases dst <;> exact .bind (.refl _) fun _ => ih smaller _ _ _

theorem evaluate_extends (p : Program) {m n : Nat} (le : m ≤ n) :
    ExtendsResult (evaluate p m) (evaluate p n) := by
  unfold evaluate
  exact ExtendsResult.bind (.refl _) fun _ =>
    ExtendsResult.bind (execute_extends p le _ _ _) fun _ => .refl _

-- A terminating computation can have any finite depth. In particular the
-- result does not depend on choosing the default depth for the release.
def Returns (p : Program) (out : List Nat) (status : Nat) : Prop :=
  ∃ fuel, evaluate p fuel = some (out, status)

theorem Returns.unique {p : Program} {out out' : List Nat} {status status' : Nat}
    (a : Returns p out status) (b : Returns p out' status') :
    out = out' ∧ status = status' := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  exact Prod.mk.inj (ExtendsResult.unique (run := fun n => evaluate p n)
    (fun le => evaluate_extends p le) hm hn)

-- A successful statement can only append to its caller's byte log.
-- Callee output precedes every write from the caller's continuation.
theorem execute_appends (p : Program) (fuel : Nat) (body : List Stmt)
    (f : Frame) (out : List Nat) :
    OnSuccess (fun r => out <+: r.2.2) (execute p fuel body f out) := by
  induction fuel generalizing body f out with
  | zero => exact .none
  | succ fuel ih =>
    cases body with
    | nil => exact .none
    | cons s rest =>
      cases s <;> simp only [execute]
      case ret => exact .bind fun _ => .pure (List.prefix_refl _)
      case bind | check => exact .bind fun _ => .bind fun _ => ih _ _ _
      case assign => exact .bind fun _ => ih _ _ _
      case print =>
        exact .bind fun _ => .bind fun _ =>
          .imp (ih _ _ _) fun _ tail => (List.prefix_append _ _).trans tail
      case bytes => exact .imp (ih _ _ _) fun _ tail => (List.prefix_append _ _).trans tail
      case loop => exact ih _ _ _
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
      case call dst callee args =>
        refine .bind fun _ => .bind fun _ => .bind fun _ => .bind_of (ih _ _ _) ?_
        intro result printed
        refine .bind fun _ => ?_
        cases dst <;> exact .bind fun _ => .imp (ih _ _ _) fun _ tail => printed.trans tail

-- A failure may discard a suffix of a linked chunk. The source result
-- determines the full output and the linked chunk list fixes that boundary.
structure RefinesEntry (p : Program) (file : Option Image) (rows : List (List Nat)) : Prop where
  checked : Agrees p file rows
  stable : ∀ fuel, 512 ≤ fuel → evaluate p fuel = evaluate p
  schedules : ∀ cfg obs, Checks file cfg obs ↔
    ∃ status, Returns p rows.flatten status ∧ obs = ⟨writeOutput cfg [] 0 rows, status, [], []⟩
  success : ∀ cfg, SuccessfulWrites cfg → ∀ out status,
    Returns p out status ↔ Checks file cfg ⟨out, status, [], []⟩

theorem Agrees.refinement {p : Program} {file : Option Image} {rows : List (List Nat)}
    (h : Agrees p file rows) : RefinesEntry p file rows := by
  have checked := h
  obtain ⟨status, run, linked, success⟩ := h
  have original : Returns p rows.flatten status := ⟨512, run⟩
  refine ⟨checked, ?_, ?_, ?_⟩
  · intro fuel le
    exact (evaluate_extends p le run).trans run.symm
  · intro cfg obs
    constructor
    · exact fun done => ⟨status, original, done.unique (linked cfg)⟩
    · rintro ⟨other, finish, rfl⟩
      obtain rfl := (original.unique finish).2
      exact linked cfg
  · intro cfg ok out result
    constructor
    · intro finish
      obtain ⟨rfl, rfl⟩ := original.unique finish
      exact success cfg ok
    · intro done
      cases (success cfg ok).unique done
      exact original

-- A failed write can expose a difference in the linked chunk boundaries.
-- With successful writes the two images need only share the decoded Core.
theorem RefinesEntry.same_schedules {p : Program} {left right : Option Image}
    {rows : List (List Nat)} (a : RefinesEntry p left rows) (b : RefinesEntry p right rows)
    (cfg : Scenario) (obs : Observation) :
    Checks left cfg obs ↔ Checks right cfg obs :=
  (a.schedules cfg obs).trans (b.schedules cfg obs).symm

theorem RefinesEntry.same_success {p : Program} {left right : Option Image}
    {xs ys : List (List Nat)} (a : RefinesEntry p left xs) (b : RefinesEntry p right ys)
    {cfg cfg' : Scenario} (ok : SuccessfulWrites cfg) (ok' : SuccessfulWrites cfg')
    (out : List Nat) (status : Nat) :
    Checks left cfg ⟨out, status, [], []⟩ ↔ Checks right cfg' ⟨out, status, [], []⟩ :=
  (a.success cfg ok out status).symm.trans (b.success cfg' ok' out status)

-- Each write loop may lose a suffix of its own chunk. Subsequent
-- chunks may still be written, so a single global prefix is too strong.
inductive ChunkPrefixes : List (List Nat) → List Nat → Prop where
  | nil : ChunkPrefixes [] []
  | cons {row rows part tail} : part <+: row → ChunkPrefixes rows tail →
      ChunkPrefixes (row :: rows) (part ++ tail)

theorem ChunkPrefixes.sublist {rows : List (List Nat)} {emitted : List Nat}
    (h : ChunkPrefixes rows emitted) : emitted.Sublist rows.flatten := by
  induction h with
  | nil => exact List.Sublist.refl _
  | cons pre _ ih => exact pre.sublist.append ih

theorem writeOutput_chunks (cfg : Scenario) (out : List Nat) (calls : Nat)
    (rows : List (List Nat)) :
    ∃ emitted, writeOutput cfg out calls rows = out ++ emitted ∧ ChunkPrefixes rows emitted := by
  cases rows with
  | nil => exact ⟨[], by rw [writeOutput, List.append_nil], .nil⟩
  | cons row rows =>
    let w := writeReply cfg out.length calls row.length
    obtain ⟨tail, eq, chunks⟩ := writeOutput_chunks cfg (out ++ row.take w.count)
      (calls + 1) (remainingWrites row rows w)
    rw [writeOutput, eq, List.append_assoc]
    refine ⟨_, rfl, ?_⟩
    unfold remainingWrites at chunks
    split at chunks
    · cases chunks with
      | cons pre rest =>
        rw [← List.append_assoc]
        obtain ⟨extra, hx⟩ := pre
        exact .cons ⟨extra, by rw [List.append_assoc, hx, List.take_append_drop]⟩ rest
    · exact .cons (List.take_prefix _ _) chunks
termination_by workLeft rows
decreasing_by exact progress _ _ _

theorem RefinesEntry.observed_bytes {p : Program} {file : Option Image}
    {rows : List (List Nat)} (agreement : RefinesEntry p file rows)
    {cfg : Scenario} {obs : Observation} (observed : Checks file cfg obs) :
    Returns p rows.flatten obs.status ∧ ChunkPrefixes rows obs.out ∧
    obs.out.Sublist rows.flatten ∧ obs.err = [] ∧ obs.live = [] := by
  obtain ⟨status, ran, rfl⟩ := (agreement.schedules cfg obs).mp observed
  obtain ⟨emitted, h, chunks⟩ := writeOutput_chunks cfg [] 0 rows
  rw [h, List.nil_append]
  exact ⟨ran, chunks, chunks.sublist, rfl, rfl⟩

-- No selected JSON witness or projected term is trusted by this
-- interface. It quantifies over all terminating runs of the Core evaluator.
structure Validated (raw : CoreBytes.Bytes) (file : Option Image)
    (rows : List (List Nat)) : Prop where
  admitted : ∃ p, CoreBytes.Projected raw decode p
  correct : ∀ p, CoreBytes.Projected raw decode p → RefinesEntry p file rows
  traces : ∀ cfg obs, Checks file cfg obs ↔
    ∃ p status, CoreBytes.Projected raw decode p ∧ Returns p rows.flatten status ∧
      obs = ⟨writeOutput cfg [] 0 rows,status,[],[]⟩

theorem validate {raw : CoreBytes.Bytes} {file : Option Image} {rows : List (List Nat)}
    {depth : Nat}
    (release : ∃ j p, CoreBytes.encode depth j = some raw ∧ decode j = some p ∧
      RefinesEntry p file rows) : Validated raw file rows := by
  obtain ⟨j,p,encoded,decoded,entry⟩ := release
  have model : CoreBytes.Projected raw decode p := ⟨depth,j,encoded,decoded⟩
  refine ⟨⟨p,model⟩, ?_, ?_⟩
  · intro q h
    cases model.unique h
    exact entry
  · intro cfg obs
    rw [entry.schedules]
    constructor
    · rintro ⟨status,done,e⟩
      exact ⟨p,status,model,done,e⟩
    · rintro ⟨q,status,h,done,e⟩
      cases model.unique h
      exact ⟨status,done,e⟩

-- A translation validator for any zero-exit writer in the fragment.
-- The tree, write boundaries and graph are untrusted witness data. Every
-- check is executable, including the closure check over machine frames.
def checkTranslation (raw : CoreBytes.Bytes) (file : Option Image) (depth : Nat)
    (tree : NativeProof.CoreJson.J) (rows : List (List Nat)) (frames : List WriteFrame) : Bool :=
  decide (CoreBytes.encode depth tree = some raw) &&
  decide ((decode tree).bind (fun p => evaluate p) = some (rows.flatten, 0)) &&
  graphOk file rows frames

theorem checkTranslation_sound {raw : CoreBytes.Bytes} {file : Option Image} {depth : Nat}
    {tree : NativeProof.CoreJson.J} {rows : List (List Nat)} {frames : List WriteFrame}
    (ok : checkTranslation raw file depth tree rows frames = true) : Validated raw file rows := by
  simp only [checkTranslation, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨encoded, result⟩, graph⟩ := ok
  obtain ⟨p, decoded, run⟩ := Option.bind_eq_some_iff.mp result
  have entry : Agrees p file rows :=
    ⟨0, run, writes_of_graph graph, successful_writes_of_graph graph⟩
  exact validate (depth := depth) ⟨tree, p, encoded, decoded, entry.refinement⟩

-- Successful writes allow different chunk lengths and schedules.
theorem Validated.same_success {raw : CoreBytes.Bytes} {left right : Option Image}
    {xs ys : List (List Nat)} (a : Validated raw left xs) (b : Validated raw right ys)
    {cfg cfg' : Scenario} (ok : SuccessfulWrites cfg) (ok' : SuccessfulWrites cfg')
    (obs : Observation) : Checks left cfg obs ↔ Checks right cfg' obs := by
  obtain ⟨p, admitted⟩ := a.admitted
  obtain ⟨status, run, _, yes⟩ := (a.correct p admitted).checked
  have done := (b.correct p admitted).success cfg' ok' xs.flatten status
  have rightDone := done.mp ⟨512,run⟩
  constructor
  · intro h
    rw [h.unique (yes cfg ok)]
    exact rightDone
  · intro h
    rw [h.unique rightDone]
    exact yes cfg ok

private theorem rows_eq {xs ys : List (List Nat)} (flat : xs.flatten = ys.flatten)
    (sizes : xs.map List.length = ys.map List.length) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at sizes
      simp only [List.flatten_cons] at flat
      have first := congrArg (List.take x.length) flat
      rw [List.take_left, sizes.1, List.take_left] at first
      subst y
      rw [List.append_cancel_left_eq] at flat
      rw [ih flat sizes.2]

-- Failed writes can expose chunk boundaries. It suffices to compare their
-- lengths. Equality of the bytes follows from the common Core alone.
theorem Validated.same_schedules {raw : CoreBytes.Bytes} {left right : Option Image}
    {xs ys : List (List Nat)} (a : Validated raw left xs) (b : Validated raw right ys)
    (sizes : xs.map List.length = ys.map List.length) (cfg : Scenario) (obs : Observation) :
    Checks left cfg obs ↔ Checks right cfg obs := by
  obtain ⟨p, admitted⟩ := a.admitted
  obtain ⟨x, runX, _⟩ := (a.correct p admitted).checked
  obtain ⟨y, runY, _⟩ := (b.correct p admitted).checked
  have done : Returns p xs.flatten x := ⟨512,runX⟩
  have flat := (done.unique (status' := y) (out' := ys.flatten) ⟨512,runY⟩).1
  cases rows_eq flat sizes
  exact (a.traces cfg obs).trans (b.traces cfg obs).symm

end Windows.Writer
