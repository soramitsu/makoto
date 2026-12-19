import ResidualDriverMillion

/-!
Express the per-call views in terms of one set of column bases and eight
physical slice descriptors. Caller memory may change between calls, but
the backing bytes are required at those same addresses on each entry.
-/
namespace NiuePay.A64.Residual.Driver
open NiuePay.Batch Bytes Chain
open AdaptiveBatch (rows)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def full (n : Word) : Lengths := ⟨n, n, n, n, n, n, n, n⟩

structure Prepared (base n : Word) (b : Bases) (data : Data) (lo hi : Word) (p : Part) : Prop where
  ledger : p.x 0 = base
  abi : Arguments.Convention p.mem p.x p.sp p.last p.args
  stack : Stores.Separate base (p.sp.toNat - 544) 552
  source : Backing p.mem b (full n) data
  separate : ∀ c, c < 8 → Stores.Separate base (b c).toNat (n.toNat * stride c)
  span : p.args.lengths = full (hi - lo)
  start : ∀ c, c < 8 → p.args.bases c = Bytes.address b c lo.toNat 0

variable {base n width lo hi : Word} {b : Bases} {data : Data} {p : Part}
    {s : Totals} {m : Memory} {supply : Supply}

/-- The reader is a proof parameter. The registers, descriptor bytes and
the entire memory supplied to Publication.invoke are unchanged. -/
def window (supply : Supply) (data : Data) : Supply := fun lo hi =>
  { supply lo hi with data := fun j => data (lo.toNat + j) }

theorem projected (placed : Prepared base n b data lo hi (supply lo hi))
    (active : lo.toNat < hi.toNat) (bound : hi.toNat ≤ n.toNat)
    (size : hi.toNat - lo.toNat ≤ 65535) :
    View base data lo hi (window supply data lo hi) := by
  let part := supply lo hi
  have count : (hi - lo).toNat = hi.toNat - lo.toNat := by rw [BitVec.toNat_sub]; omega
  have len : part.args.lengths.kind.toNat = hi.toNat - lo.toNat := by
    rw [show part.args.lengths = _ from placed.span]
    exact count
  have shape : part.args.lengths.valid := by
    rw [show part.args.lengths = _ from placed.span]
    exact ⟨by change (hi - lo).toNat ≤ 65535; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have startAt (c : Nat) (hc : c < 8) :
      (part.args.bases c).toNat = (b c).toNat + lo.toNat * stride c := by
    have stridePos : 0 < stride c := by unfold stride; split <;> decide
    have within : lo.toNat < (full n).kind.toNat := Nat.lt_of_lt_of_le active bound
    rw [show part.args.bases c = _ from placed.start c hc,
      (Bytes.location placed.source c lo.toNat 0 hc within stridePos).1]
    rfl
  have included (c : Nat) (hc : c < 8) :
      (part.args.bases c).toNat + part.args.lengths.kind.toNat * stride c ≤
        (b c).toNat + n.toNat * stride c := by
    rw [startAt c hc, Nat.add_assoc, ← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have backing : Backing part.mem part.args.bases part.args.lengths
      (fun j => data (lo.toNat + j)) := by
    constructor
    · intro c hc
      exact Nat.le_trans (included c hc) (placed.source.fit c hc)
    · intro c hc
      have aligned := placed.source.aligned c hc
      rw [startAt c hc, Nat.add_mod, Nat.mul_mod_left, aligned, Nat.zero_add, Nat.zero_mod]
    · intro c i j hc small lane
      have global : lo.toNat + i < n.toNat := by omega
      rw [atByte, startAt c hc, Nat.add_assoc (b c).toNat, ← Nat.add_mul]
      exact placed.source.bytes c (lo.toNat + i) j hc global lane
  have apart (c : Nat) (hc : c < 8) : Stores.Separate base (part.args.bases c).toNat
      (part.args.lengths.kind.toNat * stride c) := by
    have first := startAt c hc
    have last := included c hc
    have sep := placed.separate c hc
    unfold Stores.Separate at *
    omega
  exact ⟨⟨placed.ledger, shape, placed.abi, backing, apart, placed.stack⟩, len, fun _ _ => rfl⟩

theorem fromColumns (initial : Stores.RecordAt m base s)
    (prepared : ∀ i, i < 16 → Prepared base 1000000 b data (blockStart i) (blockEnd i)
      (supply (blockStart i) (blockEnd i))) :
    let r := reference s data 1000000
    ∃ e after, Completes base .timed 65535 1000000 r (window supply data) 16 m e after ∧
      Exact step s (rows data 0 1000000) ⟨r.totals, e.index, e.code.toNat⟩ ∧
      (e.passed = true ↔ r.code = 0) ∧ (e.passed = true → e.index = 1000000) := by
  apply million initial
  intro i index
  obtain ⟨lo, hi, _⟩ := schedule i index
  have bound : (blockEnd i).toNat ≤ (1000000 : Word).toNat := by
    change _ ≤ 1000000
    omega
  exact projected (prepared i index) (by omega) bound (by omega)

def Valid (width : Word) (lengths : Lengths) :=
  (0 < width.toNat ∧ width.toNat ≤ 65535) ∧
  lengths.scheduled = lengths.kind ∧ lengths.collected = lengths.kind ∧
  lengths.waived = lengths.kind ∧ lengths.count = lengths.kind ∧
  lengths.assessedCount = lengths.kind ∧ lengths.assessedFee = lengths.kind ∧
  lengths.flags = lengths.kind

instance (width : Word) (lengths : Lengths) : Decidable (Valid width lengths) := by
  unfold Valid
  infer_instance

/-- record_all has its own preflight guard, before the first batch.
An input longer than 65535 is legal when individual chunks fit. -/
def recordAll (supply : Supply) (m : Memory) (base width : Word) (lengths : Lengths) :
    Option (Word × Byte × Memory) :=
  if Valid width lengths then
    (run .all supply base width lengths.kind lengths.kind.toNat 0 m).map
      fun (e, after) => (e.index, e.code, after)
  else some (0, 7, m)

theorem rejected {lengths : Lengths} (bad : ¬Valid width lengths) :
    recordAll supply m base width lengths = some (0, 7, m) := by
  rw [recordAll, if_neg bad]

theorem service {lengths : Lengths} (ok : Valid width lengths)
    (initial : Stores.RecordAt m base s)
    (views : Views base data .all width lengths.kind supply) :
    ∃ accepted code after, recordAll supply m base width lengths = some (accepted, code, after) ∧
      Stores.RecordAt after base (reference s data lengths.kind).totals ∧
      Exact step s (rows data 0 lengths.kind.toNat)
        ⟨(reference s data lengths.kind).totals, accepted, code.toNat⟩ := by
  have limit : Limits .all width lengths.kind := ⟨ok.1.1, ok.1.2, fun h => nomatch h⟩
  have fuel : lengths.kind.toNat ≤ lengths.kind.toNat * width.toNat := by
    simpa using Nat.mul_le_mul_left lengths.kind.toNat ok.1.1
  obtain ⟨e, after, result, matchesExit, stored⟩ := start limit views initial fuel
  rw [recordAll, if_pos ok, result]
  exact ⟨_, _, _, rfl, stored, exactPrefix rfl matchesExit⟩

#print axioms projected
#print axioms fromColumns
#print axioms rejected
#print axioms service
end NiuePay.A64.Residual.Driver
