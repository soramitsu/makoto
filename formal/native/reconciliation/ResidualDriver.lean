import ResidualChain
import ResidualPublicationCall

/-!
Two 64-bit loop controls used by the Rust callers. The timed chain clamps
lo + width and asserts success at each call. record_all adds only the
remaining span and returns an absolute failure index. Inputs below have
passed the equal-column and chunk guards. Descriptor construction, source
extraction and the Rust compiler remain outside these control equations.
-/
namespace NiuePay.A64.Residual.Driver
open NiuePay.Batch Bytes Chain
open DeltaStream (observe Report)
open AdaptiveBatch (rows)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Mode where
  | timed
  | all
  deriving DecidableEq

def smaller (a b : Word) := if a < b then a else b

def upper (mode : Mode) (width n lo : Word) : Word :=
  match mode with
  | .timed => smaller (lo + width) n
  | .all => lo + smaller width (n - lo)

structure Limits (mode : Mode) (width n : Word) : Prop where
  positive : 0 < width.toNat
  small : width.toNat ≤ 65535
  sum : mode = .timed → n.toNat + width.toNat ≤ 2^64

variable {base width n lo hi : Word} {mode : Mode} {data : Data} {s : Totals} {m : Memory}

private theorem minNat (a b : Word) :
    (smaller a b).toNat = min a.toNat b.toNat := by
  unfold smaller
  simp only [BitVec.lt_def]
  split <;> omega

theorem bounds (limit : Limits mode width n) (active : lo.toNat < n.toNat) :
    let hi := upper mode width n lo
    hi.toNat = min (lo.toNat + width.toNat) n.toNat ∧
    lo.toNat < hi.toNat ∧ hi.toNat ≤ n.toNat ∧
    (hi - lo).toNat = hi.toNat - lo.toNat ∧ hi.toNat - lo.toNat ≤ 65535 := by
  have pos := limit.positive
  have small := limit.small
  have exactEnd : (upper mode width n lo).toNat = min (lo.toNat + width.toNat) n.toNat := by
    cases mode with
    | timed =>
      have fit := limit.sum rfl
      rw [upper, minNat, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    | all =>
      have sub : (n - lo).toNat = n.toNat - lo.toNat := by rw [BitVec.toNat_sub]; omega
      rw [upper, BitVec.toNat_add, minNat, sub, Nat.mod_eq_of_lt (by omega)]
      omega
  dsimp only
  rw [BitVec.toNat_sub]
  omega

/-- The new single execution and the previous paired observations agree
for every invocation at a reachable, prepared call boundary. -/
theorem invokeEq {p : Part} (initial : Stores.RecordAt m base s) (ready : Ready base p) :
    Chain.invoke (prepare base m p.mem) p.x p.sp =
      Publication.invoke (prepare base m p.mem) p.x p.sp := by
  have framed := (carry initial p.mem).2
  have abi := Arguments.stable ready.abi (by rw [ready.ledger]; exact framed)
    (Stores.stack p.sp ready.stack framed)
  have backed := Stores.stableColumns ready.backing ready.columns framed
  rw [Chain.invoke, Publication.invoke, Publication.callEq abi (fun _ => backed)]
  rw [Option.map_map]
  rfl

abbrev Supply := Word → Word → Part

/-- A view supplies the actual ABI state and backed slices for [lo,hi).
Only the in-range fields of each local column reader are constrained. -/
structure View (base : Word) (data : Data) (lo hi : Word) (p : Part) : Prop where
  ready : Ready base p
  size : p.args.lengths.kind.toNat = hi.toNat - lo.toNat
  values : ∀ j, j < hi.toNat - lo.toNat → p.data j = data (lo.toNat + j)

def Views (base : Word) (data : Data) (mode : Mode) (width n : Word) (supply : Supply) :=
  ∀ lo : Word, lo.toNat < n.toNat → (∃ i, lo.toNat = i * width.toNat) →
    View base data lo (upper mode width n lo) (supply lo (upper mode width n lo))

private theorem shifted (data localData : Data) (start i len : Nat)
    (same : ∀ j, j < len → localData (i+j) = data (start+j)) :
    rows localData i len = rows data start len := by
  induction len generalizing start i with
  | zero => rfl
  | succ len ih =>
    rw [rows, rows, show localData i = data start from same 0 (by omega)]
    congr 1
    apply ih
    intro j hj
    simpa only [Nat.add_assoc, Nat.add_comm 1 j] using same (j+1) (by omega)

theorem slice {p : Part} (v : View base data lo hi p) :
    p.rows = rows data lo.toNat (hi.toNat - lo.toNat) := by
  rw [Part.rows, v.size]
  apply shifted
  simpa using v.values

private theorem append (data : Data) (start k rest : Nat) :
    rows data start (k + rest) = rows data start k ++ rows data (start+k) rest := by
  induction k generalizing start with
  | zero => simp [rows]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [rows, ih, List.cons_append]
    rw [show start + 1 + k = start + (k+1) by omega]

theorem offsets {xs : List Row} {out : Outcome Totals}
    (exactRows : Exact step s xs out) (size : xs.length = hi.toNat - lo.toNat)
    (ascending : lo.toNat < hi.toNat) :
    (BitVec.ofNat 8 out.code).toNat = out.code ∧
    (lo + out.accepted).toNat = lo.toNat + out.accepted.toNat ∧
    if out.code = 0 then out.accepted = hi - lo ∧ lo + out.accepted = hi
    else out.code ≤ 6 ∧ (lo + out.accepted).toNat < hi.toNat := by
  obtain ⟨done, rest, rfl, used, _, stop⟩ := exactRows
  rw [List.length_append, used] at size
  rw [BitVec.toNat_ofNat, BitVec.toNat_add]
  cases rest with
  | nil =>
    change out.code = 0 at stop
    rw [List.length_nil] at size
    rw [if_pos stop]
    refine ⟨by omega, by omega, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
    · rw [BitVec.toNat_sub]; omega
    · rw [BitVec.toNat_add]; omega
  | cons r rs =>
    change out.code ≠ 0 ∧ out.code ≤ 6 ∧ _ at stop
    rw [List.length_cons] at size
    rw [if_neg stop.1]
    omega

/-- Failure retains the actual local count and range. The service returns
the absolute index. In the timed harness this is an assertion failure. -/
inductive Exit where
  | done (endIndex : Word)
  | refusal (lo hi localCount : Word) (status : Byte)

def Exit.index : Exit → Word
  | .done last => last
  | .refusal start _ used _ => start + used

def Exit.code : Exit → Byte
  | .done _ => 0
  | .refusal _ _ _ rc => rc

def Exit.passed : Exit → Bool
  | .done _ => true
  | .refusal .. => false

def Matches (mode : Mode) (width n : Word) (r : Report) (e : Exit) :=
  e.index.toNat = r.accepted ∧ e.code.toNat = r.code ∧
  match e with
  | .done last => last = n
  | .refusal start finish used rc =>
    finish = upper mode width n start ∧ finish.toNat ≤ n.toNat ∧
    (start + used).toNat = start.toNat + used.toNat ∧
    (start + used).toNat < finish.toNat ∧ rc ≠ 0 ∧ rc.toNat ≤ 6

/-- The fuel is a proof bound on the number of calls. A missing call,
insufficient fuel or an inconsistent successful assertion is a fault. -/
def drive (invoke : Chain.Invoke) (mode : Mode) (supply : Supply) (base width n : Word) :
    Nat → Word → Memory → Option (Exit × Memory)
  | 0, lo, m => if lo < n then none else some (.done n, m)
  | fuel+1, lo, m => do
    if lo < n then
      let hi := upper mode width n lo
      let p := supply lo hi
      let (out, after) ← invoke (prepare base m p.mem) p.x p.sp
      let code := BitVec.ofNat 8 out.code
      if code ≠ 0 then return (.refusal lo hi out.accepted code, after)
      if mode = .timed ∧ out.accepted ≠ hi - lo then none
      else drive invoke mode supply base width n fuel hi after
    else return (.done n, m)

abbrev run := drive Publication.invoke

variable {supply : Supply}

/-- The caller only learns the two return registers. Its next invocation
uses the preceding machine's byte writes, even when the capacity decision
or the adaptive selector changes at a later boundary. -/
theorem linked (limit : Limits mode width n) (views : Views base data mode width n supply)
    (initial : Stores.RecordAt m base s) (fuel : Nat) (start : lo.toNat ≤ n.toNat)
    (aligned : lo.toNat < n.toNat → ∃ i, lo.toNat = i * width.toNat)
    (enough : n.toNat - lo.toNat ≤ fuel * width.toNat) :
    let expected := observe s lo.toNat (rows data lo.toNat (n.toNat - lo.toNat))
    ∃ e after, run mode supply base width n fuel lo m = some (e, after) ∧
      Matches mode width n expected e ∧ Stores.RecordAt after base expected.totals := by
  dsimp only
  induction fuel generalizing s m lo with
  | zero =>
    rw [Nat.zero_mul] at enough
    have last : ¬ lo < n := by rw [BitVec.lt_def]; omega
    have same : lo.toNat = n.toNat := by omega
    rw [run, drive, if_neg last, same, Nat.sub_self, rows, observe]
    exact ⟨_, _, rfl, ⟨rfl, rfl, rfl⟩, initial⟩
  | succ fuel ih =>
    by_cases active : lo < n
    · have activeNat := BitVec.lt_def.mp active
      let hi := upper mode width n lo
      let p := supply lo hi
      have view : View base data lo hi p := views lo activeNat (aligned activeNat)
      obtain ⟨endEq, asc, bound, _, _⟩ := bounds limit activeNat
      change lo.toNat < hi.toNat at asc
      change hi.toNat ≤ n.toNat at bound
      change hi.toNat = min (lo.toNat + width.toNat) n.toNat at endEq
      obtain ⟨out, next, call, stored, exactRows⟩ := Publication.one base m s p initial view.ready
      have size : p.rows.length = hi.toNat - lo.toNat := by
        rw [slice view, AdaptiveBatch.length]
      obtain ⟨code, noWrap, relative⟩ := offsets exactRows size asc
      have parts : rows data lo.toNat (n.toNat - lo.toNat) =
          p.rows ++ rows data hi.toNat (n.toNat - hi.toNat) := by
        rw [slice view]
        conv => lhs; rw [show n.toNat - lo.toNat =
          (hi.toNat - lo.toNat) + (n.toNat - hi.toNat) by omega, append]
        rw [show lo.toNat + (hi.toNat - lo.toNat) = hi.toNat by omega]
      rw [parts, DeltaStream.extend exactRows, run, drive, if_pos active]
      simp only [show supply lo (upper mode width n lo) = p from rfl, call,
        Option.bind_eq_bind, Option.bind_some]
      by_cases ok : out.code = 0
      · rw [if_pos ok] at relative
        have zero : BitVec.ofNat 8 out.code = 0 := by rw [ok]; rfl
        have count : ¬(mode = .timed ∧ out.accepted ≠ hi - lo) := fun h => h.2 relative.1
        rw [if_pos ok, if_neg (show ¬ BitVec.ofNat 8 out.code ≠ 0 from fun h => h zero), if_neg count,
          ← noWrap, relative.2]
        rw [Nat.succ_mul] at enough
        apply ih (lo := hi) stored bound
        · intro more
          obtain ⟨i, startAt⟩ := aligned activeNat
          exact ⟨i + 1, by rw [Nat.succ_mul]; omega⟩
        · omega
      · rw [if_neg ok] at relative
        have bad : BitVec.ofNat 8 out.code ≠ 0 := by
          intro h
          rw [h] at code
          exact ok code.symm
        rw [if_neg ok, if_pos bad]
        refine ⟨.refusal lo hi out.accepted (BitVec.ofNat 8 out.code), next, rfl,
          ⟨noWrap, code, rfl, bound, noWrap, relative.2, bad, ?_⟩, stored⟩
        rw [code]; exact relative.1
    · have same : lo.toNat = n.toNat := by rw [BitVec.lt_def] at active; omega
      rw [run, drive, if_neg active, same, Nat.sub_self, rows, observe]
      exact ⟨_, _, rfl, ⟨rfl, rfl, rfl⟩, initial⟩

#print axioms bounds
#print axioms invokeEq
#print axioms slice
#print axioms offsets
#print axioms linked
end NiuePay.A64.Residual.Driver
