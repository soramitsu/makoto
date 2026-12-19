import ResidualPublicationWalk

/-!
Decode once, execute once and materialize the resulting ledger events.
Neither the separate store interpreter nor the source specification is
called by this execution. Equality to the earlier pair of observations is
a consequence. The direct contract and chunk theorem do not depend on it.
-/
namespace NiuePay.A64.Residual.Publication
open NiuePay.Batch Bytes Arguments
open DeltaStream (observe)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def execute (n : Lengths) (m : Memory) (base : Word) (b : Bases) : Option Stores.ResultBytes := do
  let opening ← Stores.readTotals m base
  let (out, log) ← run n opening m b
  return ⟨out, log, Stores.flush m base log⟩

def call (m : Memory) (x : Registers) (sp : Word) : Option Stores.ResultBytes := do
  let a ← decode m x sp
  execute a.lengths m (x 0) a.bases

variable {m : Memory} {x : Registers} {sp last : Word} {a : Inputs}
    {s : Totals} {data : Data} {n : Lengths} {b : Bases}

private theorem fromBytes (s : Totals) (backed : n.valid → Backing m b n data) :
    Execution.run Physical.addressed n s m b =
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data := by
  rw [← Execution.fromBytes s backed]
  exact congrArg (fun f : Word → Option (Outcome Totals) => (Execution.sample n m b).bind f)
    (funext (Physical.agreement n s (read m b)))

theorem executeEq (base : Word) (backed : n.valid → Backing m b n data) :
    execute n m base b = Stores.execute n m base b := by
  have same (opening : Totals) : run n opening m b = Stores.trace n opening m b := by
    rw [runTrace, fromBytes opening backed, Stores.traceBatch opening backed]
  unfold execute Stores.execute
  simp only [same]

theorem callEq (abi : Convention m x sp last a)
    (backed : a.lengths.valid → Backing m a.bases a.lengths data) :
    Execution.call Physical.addressed m x sp = (call m x sp).map fun result =>
      (result.out, result) := by
  unfold Execution.call call
  rw [arguments abi]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [← executeEq (x 0) backed]
  unfold execute
  simp only [Option.bind_eq_bind, runTrace]
  cases Stores.readTotals m (x 0) with
  | none => rfl
  | some opening =>
    simp only [Option.bind_some]
    cases Execution.run Physical.addressed a.lengths opening m a.bases <;> rfl

-- The byte proof starts at the physical log. In particular a valid
-- zero-row invocation still writes every word, unlike a shape failure.
private theorem materialize {base : Word} (layout : Stores.Layout m base sp s b n data)
    (out : Outcome Totals) (post : BatchPost n s (AdaptiveBatch.rows data 0 n.kind.toNat) out) :
    let log := if n.valid then Stores.image out.totals else []
    Stores.Published m base sp b n data ⟨out, log, Stores.flush m base log⟩ := by
  let log := if n.valid then Stores.image out.totals else []
  let final := Stores.flush m base log
  have bytes : Stores.RecordAt final base out.totals := by
    by_cases valid : n.valid
    · simp only [final, log, if_pos valid]
      exact Stores.writeImage layout.opening out.totals
    · have bad := (post.shape.resolve_right (fun h => valid h.1)).2
      simp only [final, log, if_neg valid, bad]
      exact layout.opening
  have framed : Stores.Framed base m final := by
    by_cases valid : n.valid
    · simp only [final, log, if_pos valid]
      exact Stores.unchanged layout.opening _
    · simp only [final, log, if_neg valid]
      exact fun _ _ => rfl
  refine ⟨rfl, bytes, Stores.readback bytes, framed,
    fun valid => Stores.stableColumns (layout.backed valid) (layout.columns valid) framed,
    Stores.stack sp layout.stack framed, ?_⟩
  intro bad
  change final = m
  simp only [final, log, if_neg bad]
  rfl

theorem linked (abi : Convention m x sp last a)
    (layout : Stores.Layout m (x 0) sp s a.bases a.lengths data) :
    ∃ result : Stores.ResultBytes,
      call m x sp = some result ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) a.lengths s data =
        some result.out ∧
      BatchPost a.lengths s (AdaptiveBatch.rows data 0 a.lengths.kind.toNat) result.out ∧
      Stores.Published m (x 0) sp a.bases a.lengths data result ∧
      decode result.after x sp = some a := by
  obtain ⟨out, core, post, _⟩ := AdaptiveBatch.releasedBatch .residual a.lengths s data
  have published := materialize layout out post
  let log := if a.lengths.valid then Stores.image out.totals else []
  refine ⟨⟨out, log, Stores.flush m (x 0) log⟩, ?_, core, post, published,
    arguments (Arguments.stable abi published.other published.stack)⟩
  unfold call execute
  rw [arguments abi]
  simp only [Option.bind_eq_bind, Option.bind_some, Stores.readback layout.opening]
  rw [runTrace, fromBytes s layout.backed, core]
  rfl

def invoke : Chain.Invoke := fun m x sp =>
  (call m x sp).map fun result => (result.out, result.after)

theorem one : Chain.Correct invoke := by
  intro base m s p initial ready
  obtain ⟨before, framed⟩ := Chain.carry initial p.mem
  have abi : Convention (Chain.prepare base m p.mem) p.x p.sp p.last p.args :=
    Arguments.stable ready.abi (by rw [ready.ledger]; exact framed)
      (Stores.stack p.sp ready.stack framed)
  have placed : Stores.Layout (Chain.prepare base m p.mem) (p.x 0) p.sp s
      p.args.bases p.args.lengths p.data := by
    rw [ready.ledger]
    exact ⟨before, fun _ => Stores.stableColumns ready.backing ready.columns framed,
      fun _ => ready.columns, ready.stack⟩
  obtain ⟨result, call, _, post, pub, _⟩ := linked abi placed
  refine ⟨result.out, result.after, ?_, ?_, ?_⟩
  · rw [invoke, call]
    rfl
  · rw [← ready.ledger]
    exact pub.bytes
  · exact (post.shape.resolve_left (fun h => h.1 ready.shape)).2

theorem linkedChunks {base : Word} (initial : Stores.RecordAt m base s)
    (k : Nat) (parts : List Chain.Part) (ready : ∀ part ∈ parts, Chain.Ready base part) :
    ∃ after, Chain.drive invoke base m k parts =
      some (observe s k (parts.map Chain.Part.rows).flatten, after) ∧
      Stores.RecordAt after base (observe s k (parts.map Chain.Part.rows).flatten).totals :=
  Chain.compose one initial k parts ready

#print axioms executeEq
#print axioms callEq
#print axioms linked
#print axioms one
#print axioms linkedChunks
end NiuePay.A64.Residual.Publication
