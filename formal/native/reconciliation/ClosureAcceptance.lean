import ClosureResult

/-!
Converse to the existence theorem. Start from a modeled return with
the actual observed pairs and memory. Neither validity of the input
rows nor the claimed totals are premises. A truncated status cannot
mask a callee refusal because its reached return proves a byte bound.
-/
namespace NiuePay.A64.ClosureAcceptance
open NiuePay.Batch ColumnMemory RecordMemory ClosureFrame ClosureMemory ClosureSequence
open ClosureBridge ClosureResult
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {image : List Nat} {first panic slide : Word} {x : Regs} {m last : Memory}
  {cols : Word} {b : Bases} {rows : List Row} {n : Lengths}
  {cs : List ClosureCalls.Call} {results : List ClosureCalls.ResultPair}
  {t : Totals} {out : Outcome Totals}

theorem fits {read : Count.Reader} (ok : Linked slide x m t read out) : out.code < 256 := by
  obtain ⟨_, _, _, _, _, _, edge, _⟩ := ok
  rcases edge with ⟨_, reached⟩ | ⟨_, _, _, _, _, _, _, reached⟩
  all_goals
    obtain ⟨_, _, _, _, _, _, _, small, _⟩ := reached
    exact small

theorem noTruncation (small : out.code < 256) {expected : Word}
    (pair : ClosureCalls.observe out.accepted (BitVec.ofNat 64 out.code) = (expected, 0)) :
    out = ⟨out.totals, expected, 0⟩ := by
  have a := congrArg Prod.fst pair
  have c := congrArg (fun x => x.2.toNat) pair
  change out.accepted = expected at a
  change ((BitVec.ofNat 64 out.code).setWidth 8).toNat = 0 at c
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : out.code < 2^64),
    Nat.mod_eq_of_lt small] at c
  cases out
  simp_all

theorem calls (f : Frame x) (tr : Trace image first slide x cols b n m cs results last)
    (ok : results = (cs.map ClosureCalls.Call.range).map (fun (lo,hi) => (hi-lo,0))) :
    Count.Calls b n (sp x) (batchSP x) m (cs.map ClosureCalls.Call.range) last ∧
    Stable x m last := by
  induction tr with
  | nil => exact ⟨.nil _, fun _ _ => rfl⟩
  | @cons c mem last caller out snap rest pairs bound range rep writes run edge tail ih =>
    rw [List.map_cons, ClosureCalls.Call.range, List.map_cons, List.cons.injEq] at ok
    obtain ⟨next, stable⟩ := ih ok.2
    have eq := noTruncation (fits edge) ok.1
    rw [eq] at run
    have firstWrite := stableStep (m := mem) (last := mem) f (fun _ _ => rfl) out.totals
    refine ⟨.cons range rep.read writes run (.refl slots) next, ?_⟩
    exact fun q inside => (stable q inside).trans (firstWrite q inside)

/-- An actual return from the modeled call sequence, allowing arbitrary
result pairs and any return contents produced by its decoded suffix. -/
def Returned (image : List Nat) (first panic slide : Word) (x : Regs) (cols : Word)
    (b : Bases) (m : Memory) (ret : Return) : Prop :=
  ∃ calls results last,
    ClosureFrame.start (image.take 14) x m = some (prepared x m cols) ∧
    ClosureCalls.decode image first panic = some calls ∧
    Trace image first slide x cols b (sliceLengths 1000000)
      (startMem x m cols) calls results last ∧
    ClosureCalls.run image first panic results = some 261 ∧
    ClosureFrame.finish ((image.drop 261).take 17) (live x cols) last = some ret

def sumRows (rows : List Row) := rows.foldl (fun acc r => (step acc r).1) blank

private theorem fold {start : Totals} (h : Accepted step start rows t) :
    rows.foldl (fun acc r => (step acc r).1) start = t := by
  induction h with
  | nil => rfl
  | snoc _ one ih => simp [List.foldl_append, ih, one]

theorem allRows (h : Exact step blank rows ⟨t,1000000,0⟩) : t = sumRows rows := by
  obtain ⟨done, rest, whole, _, ok, stop⟩ := h
  cases rest with
  | nil =>
    rw [List.append_nil] at whole
    rw [whole]
    exact (fold ok).symm
  | cons => exact False.elim (stop.1 rfl)

theorem sound {ret : Return} (code : Code image first panic)
    (p : Private x cols b (sliceLengths 1000000))
    (capture : read64 m (x 0) = some cols)
    (source : Backing m b (sliceLengths 1000000) rows)
    (ended : Returned image first panic slide x cols b m ret) :
    (∀ r ∈ rows, r.valid) ∧
    readTuple ret.mem (x 8) = some (sumRows rows) ∧ ret.target = x 30 ∧ ret.sp = x 31 ∧
    Sums blank (sumRows rows) (fun weight => (rows.map weight).sum) ∧
    (∀ q, ¬(space x).contains q → ¬(totalsArea (x 8)).contains q → ret.mem q = m q) := by
  obtain ⟨cs, pairs, last, _, dec, trace, ok, done⟩ := ended
  have plan := ClosureCalls.ranges code.calls
  rw [dec, Option.map_some, Option.some.injEq] at plan
  have eq := (ClosureCalls.checked code.calls pairs).mp ok
  obtain ⟨runs, stable⟩ := calls p.frame trace (by rw [plan]; exact eq)
  rw [plan] at runs
  have empty := (initial p.frame capture).2
  obtain ⟨_, t, read, _, _, exactRows, valid, sums, _⟩ :=
    Count.physicalMillion (backing p source) source.size empty (separation p) runs
  have unique : t = sumRows rows := allRows exactRows
  subst t
  obtain ⟨retEq, _, rest⟩ := result p.frame stable read (live x cols) rfl rfl
  rw [code.suffixEq, retEq] at done
  cases Option.some.inj done
  refine ⟨valid, observe p.frame last _, rfl, rfl, sums, ?_⟩
  intro q away out
  have free : ¬(area x).contains q := by
    obtain ⟨a, e, i⟩ := splitStack p
    have top := (spBounds p.frame).1
    unfold Region.contains at away
    change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176)
    omega
  exact (rest q out).trans ((outside p.frame trace q free).trans (outsideFrame p.frame q free))

theorem iffValid (code : Code image first panic) (slide : Word)
    (p : Private x cols b (sliceLengths 1000000))
    (capture : read64 m (x 0) = some cols)
    (h : Header m cols b (sliceLengths 1000000))
    (source : Backing m b (sliceLengths 1000000) rows) :
    (∃ ret, Returned image first panic slide x cols b m ret) ↔ ∀ r ∈ rows, r.valid := by
  constructor
  · rintro ⟨ret, ok⟩
    exact (sound code p capture source ok).1
  · intro good
    obtain ⟨last, t, obs, _⟩ := million code slide p capture h source good
    obtain ⟨calls, results, init, dec, _, _, trace, passes, done, _⟩ := obs
    exact ⟨_, calls, results, last, init, dec, trace, passes, done⟩

#print axioms fits
#print axioms noTruncation
#print axioms calls
#print axioms allRows
#print axioms sound
#print axioms iffValid
end NiuePay.A64.ClosureAcceptance
