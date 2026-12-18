import ResidualStoresProof
import ResidualStoresMixed
import ResidualStoresMemory

/-!
Compose the linked scalar cuts, verified selector and byte reads with
the ledger writes. No intermediate write may be hidden by a later
overwrite. The log is empty for every backedge and every shape refusal.
It contains the twelve ascending stores for every other terminal cut.
-/
namespace NiuePay.A64.Residual.Stores
open NiuePay.Batch Bytes
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def row : Adaptive.Head → Lengths → Totals → Totals → Word → Row → Result
  | .regular => Fast.regular
  | .mixed => Fast.run
  | .checked => Slow.checked

private theorem rowExact (h : Adaptive.Head) (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    row h n s d i r = (machine.row h n s d i r).map rowLog := by
  cases h
  · exact checkedTrace n s d i r
  · exact regularTrace n s d i r
  · exact mixedTrace n s d i r

def walk (n : Lengths) (s : Totals) (read : Nat → Option Row) :
    Nat → Result → Option (Outcome Totals × Log)
  | _, none => none
  | _, some (.done out, log) => some (out, log)
  | 0, some (.loop .., _) => none
  | fuel+1, some (.loop h i d, log) =>
    match read i.toNat with
    | none => none
    | some r =>
      let more := (row h n s d i r).map fun (cut, stores) => (cut, log ++ stores)
      walk n s read fuel more

private theorem rowWalk (n : Lengths) (s : Totals) (read : Nat → Option Row)
    (fuel : Nat) (t : Option Adaptive.Stop) :
    walk n s read fuel (t.map rowLog) =
      (Adaptive.walk machine n s read fuel t).map fun out => (out, image out.totals) := by
  induction fuel generalizing t with
  | zero =>
    cases t with
    | none => rfl
    | some cut => cases cut <;> rfl
  | succ k ih =>
    cases t with
    | none => rfl
    | some cut =>
      cases cut with
      | done => rfl
      | loop h i d =>
        cases rd : read i.toNat with
        | none => simp only [Option.map_some, rowLog, walk, Adaptive.walk, rd]; rfl
        | some r =>
          simp only [Option.map_some, rowLog, walk, Adaptive.walk, rd, rowExact, List.nil_append]
          rw [Option.map_map]
          exact ih (machine.row h n s d i r)

def trace (n : Lengths) (s : Totals) (m : Memory) (b : Bases) :=
  let changes := if n.valid ∧ 1024 ≤ n.kind.toNat then Selector.measured.value (kinds m b) else 0
  walk n s (read m b) n.kind.toNat (Begin.entry n s changes)

variable {n : Lengths} {s : Totals} {m : Memory} {b : Bases} {data : Data}

theorem traceBatch (s : Totals) (backed : n.valid → Backing m b n data) :
    trace n s m b =
      (AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data).map
        fun out => (out, if n.valid then image out.totals else []) := by
  rw [← batchFromBytes s backed]
  unfold trace
  dsimp only
  rw [entryTrace]
  by_cases valid : n.valid
  · have same (changes : Word) :
        (entry n s changes).map entryLog = (machine.enter n s changes).map rowLog := by
      change _ = (entry n s changes).map rowLog
      rw [entryEq, Deferred.entrySpec, if_pos valid]
      split
      · rfl
      · split <;> rfl
    simp only [same, if_pos valid]
    exact rowWalk _ _ _ _ _
  · change _ = (Adaptive.walk machine n s (read m b) n.kind.toNat (entry n s _)).map _
    simp only [entryEq, Deferred.entrySpec, if_neg valid, Adaptive.tag, Option.map_some,
      entryLog, if_true, walk, Adaptive.walk]

structure ResultBytes where
  out : Outcome Totals
  writes : Log
  after : Memory

/-- The opening record and each row come from the initial byte image.
Delaying the writeback is justified by rowWalk and the per-cut log checks. -/
def execute (n : Lengths) (m : Memory) (base : Word) (b : Bases) : Option ResultBytes := do
  let opening ← readTotals m base
  let (out, writes) ← trace n opening m b
  return ⟨out, writes, flush m base writes⟩

structure Layout (m : Memory) (base sp : Word) (s : Totals) (b : Bases)
    (n : Lengths) (data : Data) : Prop where
  opening : RecordAt m base s
  backed : n.valid → Backing m b n data
  columns : n.valid → ∀ c, c < 8 → Separate base (b c).toNat (n.kind.toNat * stride c)
  stack : Separate base (sp.toNat - 544) 552

/-- Frame guarantees apply to the ledger writeback. Private stack
scratch and register restoration are checked separately. -/
structure Published (m : Memory) (base sp : Word) (b : Bases) (n : Lengths)
    (data : Data) (result : ResultBytes) : Prop where
  log : result.writes = if n.valid then image result.out.totals else []
  bytes : RecordAt result.after base result.out.totals
  decoded : readTotals result.after base = some result.out.totals
  other : Framed base m result.after
  columns : n.valid → Backing result.after b n data
  stack : ∀ p : Word, sp.toNat - 544 ≤ p.toNat → p.toNat < sp.toNat + 8 → result.after p = m p
  malformed : ¬n.valid → result.after = m

theorem batch {base sp : Word} (layout : Layout m base sp s b n data) :
    ∃ result, execute n m base b = some result ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data = some result.out ∧
      BatchPost n s (AdaptiveBatch.rows data 0 n.kind.toNat) result.out ∧
      Published m base sp b n data result := by
  obtain ⟨out, core, post, _⟩ := AdaptiveBatch.releasedBatch .residual n s data
  let writes := if n.valid then image out.totals else []
  let final := flush m base writes
  have bytes : RecordAt final base out.totals := by
    by_cases valid : n.valid
    · simp only [final, writes, if_pos valid]
      exact writeImage layout.opening out.totals
    · have bad := (post.shape.resolve_right (fun h => valid h.1)).2
      simp only [final, writes, if_neg valid, bad]
      exact layout.opening
  have framed : Framed base m final := by
    by_cases valid : n.valid
    · simp only [final, writes, if_pos valid]
      exact unchanged layout.opening _
    · simp only [final, writes, if_neg valid]
      exact fun _ _ => rfl
  refine ⟨⟨out, writes, final⟩, ?_, core, post, rfl, bytes, readback bytes, framed,
    fun valid => stableColumns (layout.backed valid) (layout.columns valid) framed,
    stack sp layout.stack framed, ?_⟩
  · rw [execute, readback layout.opening]
    change (trace n s m b).bind _ = _
    rw [traceBatch s layout.backed, core]
    rfl
  · intro bad
    change final = m
    simp only [final, writes, if_neg bad]
    rfl

#print axioms traceBatch
#print axioms batch
end NiuePay.A64.Residual.Stores
