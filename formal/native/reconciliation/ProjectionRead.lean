import ProjectionPrefix

/-!
Model the producer indices evaluated by batches after reservation.
Each call consumes all of [lo,hi) before testing the status. The
machine computes hi from the space remaining in the input. Rounding
up to the next multiple of width is only a mathematical description
of the read count and could exceed the machine word range.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch
open DeltaStream (Report shape)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def upperIndex (width len lo : Nat) := lo + min width (len - lo)

/-- Reject an impossible call result or an unrepresentable index in
the trace model. The assertions test the accepted count relative to
the length of the current slice. -/
def safeCall (width len lo hi : Nat) (out : Outcome Totals) : Prop :=
  lo < hi ∧ hi ≤ len ∧ hi - lo ≤ min width len ∧
  lo < 2^64 ∧ hi < 2^64 ∧ lo + out.accepted.toNat < 2^64 ∧ out.code < 256 ∧
  if out.code = 0 then out.accepted.toNat = hi - lo else out.accepted.toNat < hi - lo

instance (width len lo hi : Nat) (out : Outcome Totals) :
    Decidable (safeCall width len lo hi out) := by unfold safeCall; infer_instance

def trace (width len : Nat) : Nat → Totals → Nat → List Row → Option (Report × List Nat)
  | _, s, lo, [] => some (⟨s,lo,0⟩,[])
  | 0, _, _, _ :: _ => none
  | fuel+1, s, lo, r :: rs => do
    let hi := upperIndex width len lo
    let reads := List.range' lo (hi-lo)
    let part := (r :: rs).take (hi-lo)
    let out ← Linked.call (shape part.length) s part
    if safeCall width len lo hi out then
      if out.code = 0 then
        let (result,tail) ← trace width len fuel out.totals hi ((r :: rs).drop width)
        return (result,reads ++ tail)
      else return (⟨out.totals,lo + out.accepted.toNat,out.code⟩,reads)
    else none

def batches (width : Nat) (s : Totals) (rows : List Row) :=
  if 0 < width ∧ width ≤ 65535 then trace width rows.length (passes width rows.length) s 0 rows
  else none

def readEnd (width len : Nat) (o : Report) :=
  if o.code = 0 then len else min len ((o.accepted / width + 1) * width)

variable {width lo len : Nat} {rows : List Row} {s : Totals} {o : Report}

private theorem spanSize (remaining : lo + rows.length = len) :
    upperIndex width len lo - lo = (rows.take width).length := by
  rw [upperIndex, List.length_take]
  omega

theorem nextCall (positive : 0 < width) (small : width ≤ 65535)
    (size : len < 2^64) (remaining : lo + rows.length = len) (active : lo < len) (opening : Totals) :
    let part := rows.take width
    ∃ out, Linked.call (shape part.length) opening part = some out ∧
      safeCall width len lo (upperIndex width len lo) out := by
  let part := rows.take width
  have short : part.length ≤ 65535 := Nat.le_trans (List.length_take_le _ _) small
  have same : part.length = (shape part.length).kind.toNat := by
    change part.length = (BitVec.ofNat 64 part.length).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have good : (shape part.length).valid :=
    ⟨same ▸ short,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨out,call,post,_⟩ := Linked.batch _ opening part (fun _ => same)
  obtain ⟨codes,bound,complete⟩ := (post.shape.resolve_left (fun h => h.1 good)).2.bounds
  refine ⟨out,call,?_⟩
  have span : upperIndex width len lo - lo = part.length := spanSize remaining
  unfold safeCall upperIndex at *
  split <;> omega

private theorem endpoint {n : Nat}
    (bad : o.code ≠ 0) (inside : lo ≤ o.accepted ∧ o.accepted < upperIndex width len lo)
    (align : lo = n * width) :
    readEnd width len o = upperIndex width len lo := by
  rw [readEnd, if_neg bad]
  unfold upperIndex at *
  have pos : o.accepted / width = n := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  rw [pos, Nat.succ_mul]
  omega

private theorem joinReads {hi last : Nat} (advance : lo < hi) (more : hi ≤ last) :
    List.range' lo (hi-lo) ++ List.range' hi (last-hi) = List.range' lo (last-lo) := by
  have eq := List.range'_append (s := lo) (m := hi-lo) (n := last-hi) (step := 1)
  rw [Nat.one_mul, show lo + (hi-lo) = hi by omega, show hi-lo+(last-hi) = last-lo by omega] at eq
  exact eq

private theorem traced (positive : 0 < width) (small : width ≤ 65535)
    (size : len < 2^64) (fuel : Nat) (remaining : lo + rows.length = len)
    (align : lo = len ∨ ∃ n, lo = n * width)
    (ran : loop width fuel s lo rows = some o) :
    lo ≤ readEnd width len o ∧
    trace width len fuel s lo rows = some (o,List.range' lo (readEnd width len o - lo)) := by
  induction fuel generalizing s lo rows with
  | zero =>
    cases rows with
    | nil =>
      cases Option.some.inj (show some (⟨s,lo,0⟩ : Report) = some o from ran)
      simp [readEnd, trace, show lo = len by simpa using remaining]
    | cons => contradiction
  | succ fuel ih =>
    cases rows with
    | nil =>
      cases Option.some.inj (show some (⟨s,lo,0⟩ : Report) = some o from ran)
      simp [readEnd, trace, show lo = len by simpa using remaining]
    | cons r rs =>
      have active : lo < len := by rw [List.length_cons] at remaining; omega
      obtain ⟨n,aligned⟩ := align.resolve_left (by omega)
      obtain ⟨out,call,ok⟩ := nextCall positive small size remaining active s
      have same : (r :: rs).take (upperIndex width len lo - lo) = (r :: rs).take width := by
        rw [spanSize remaining, List.take_eq_take_iff, List.length_take]
        omega
      simp only [loop,call,Option.bind_eq_bind,Option.bind_some] at ran
      rw [trace]
      simp only [same,call,Option.bind_eq_bind,Option.bind_some,if_pos ok]
      obtain ⟨advance,_,_,_,_,_,_,used⟩ := ok
      by_cases success : out.code = 0
      · rw [if_pos success] at used ran ⊢
        have eq : lo + out.accepted.toNat = upperIndex width len lo := by omega
        rw [eq] at ran
        have tail : upperIndex width len lo + ((r :: rs).drop width).length = len := by
          rw [List.length_drop,upperIndex]
          omega
        have next : upperIndex width len lo = len ∨ ∃ m, upperIndex width len lo = m * width := by
          by_cases last : upperIndex width len lo = len
          · exact .inl last
          · refine .inr ⟨n+1,?_⟩
            rw [Nat.succ_mul]
            unfold upperIndex at *
            omega
        obtain ⟨later,reads⟩ := ih tail next ran
        refine ⟨by omega,?_⟩
        rw [reads]
        simp only [Option.bind_some,joinReads advance later]
        rfl
      · rw [if_neg success] at used ran ⊢
        cases Option.some.inj ran
        have endEq := endpoint (o := ⟨out.totals,lo + out.accepted.toNat,out.code⟩)
          (len := len) (width := width) success (by dsimp; omega) aligned
        rw [endEq]
        exact ⟨Nat.le_of_lt advance,rfl⟩

/-- Every producer index occurs once in order up to the end of the
first refused slice, or the end of the input on success. -/
theorem readTrace (positive : 0 < width) (small : width ≤ 65535)
    (size : rows.length < 2^64) (ran : stream width s rows = some o) :
    batches width s rows = some (o,List.range (readEnd width rows.length o)) := by
  rw [stream,if_pos ⟨positive,small⟩] at ran
  rw [batches,if_pos ⟨positive,small⟩,List.range_eq_range']
  exact (traced positive small size _ (Nat.zero_add _) (.inr ⟨0,(Nat.zero_mul _).symm⟩) ran).2

theorem readBound (positive : 0 < width) (size : rows.length < 2^64)
    (ran : stream width s rows = some o) :
    let last := readEnd width rows.length o
    last ≤ rows.length ∧ last < 2^64 ∧
    (if o.code = 0 then last = rows.length else o.accepted < last ∧ last - o.accepted ≤ width) := by
  have post := summary size ran
  by_cases success : o.code = 0
  · simp [readEnd,success,size]
  · have shorter := (post.failed success).1
    have div := Nat.div_add_mod o.accepted width
    have modulus := Nat.mod_lt o.accepted positive
    rw [Nat.mul_comm] at div
    simp only [readEnd,if_neg success,Nat.succ_mul]
    omega

#print axioms nextCall
#print axioms readTrace
#print axioms readBound
end NiuePay.A64.Deferred.Capture.Projection
