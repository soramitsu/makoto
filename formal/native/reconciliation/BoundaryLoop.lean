import BoundaryControl

/-!
Run the scalar control path with the decoded Makoto batch as the
callee. A push contributes one row in producer order. The physical
representation of those rows is handled separately by ProjectionExecute.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Boundary
open NiuePay.Batch
open DeltaStream (Report shape)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

abbrev Noise := Nat → BitVec 56

def statusReg (noise : Noise) (i code : Nat) := reg ((noise i).toNat * 256 + code)

theorem lowByte (noise : Noise) (i code : Nat) (bound : code < 256) :
    (statusReg noise i code).toNat % 256 = code := by
  have := (noise i).isLt
  rw [statusReg,fits (by omega)]
  omega

def dispatch (c : Control) (noise : Noise) (len : Nat) :
    Nat → Totals → Nat → List Row → Option (Report × List Nat)
  | _, s, lo, [] => some (⟨s,lo,0⟩,[])
  | 0, _, _, _ :: _ => none
  | fuel+1, s, lo, r :: rs => do
    let x25 := reg len
    let x23 := reg lo
    let n := count c x25 x23
    let saved := high c x25 x23
    if x23.toNat ≥ saved.toNat then none else
      let reads ← pushes c n.toNat lo n
      let part := (r :: rs).take reads.length
      let out ← Linked.call (shape part.length) s part
      match route x25 x23 n saved out.accepted (statusReg noise lo out.code) with
      | .inconsistent => none
      | .finish k code => return (⟨out.totals,k,code⟩,reads)
      | .again next =>
        let (result,tail) ← dispatch c noise len fuel out.totals next ((r :: rs).drop reads.length)
        return (result, reads ++ tail)

variable {len lo : Nat} {rows : List Row}

theorem lockstep (size : len < 2^64) (left : lo + rows.length = len)
    (noise : Noise) (fuel : Nat) (s : Totals) :
    dispatch fixed noise len fuel s lo rows = trace 65535 len fuel s lo rows := by
  induction fuel generalizing lo rows s with
  | zero => cases rows <;> rfl
  | succ fuel ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      have active : lo < len := by rw [List.length_cons] at left; omega
      obtain ⟨_,width,last,advance,limit,pos,small⟩ := span size active
      let k := min 65535 (len-lo)
      have delta : upperIndex 65535 len lo - lo = k := by
        unfold upperIndex k
        omega
      change (count fixed (reg len) (reg lo)).toNat = k at width
      have reads := countdown (n := k) lo pos (by omega) _ width
      have part : (r :: rs).take k = (r :: rs).take 65535 := by
        rw [List.take_eq_take_iff]
        unfold k
        omega
      have drop : (r :: rs).drop k = (r :: rs).drop 65535 := by
        unfold k
        rw [show len - lo = (r :: rs).length by omega]
        by_cases full : 65535 ≤ (r :: rs).length
        · rw [Nat.min_eq_left full]
        · rw [Nat.min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]
      obtain ⟨out,call,ok⟩ := nextCall (width := 65535) (by decide) (by decide) size left active s
      have code := ok.2.2.2.2.2.2.1
      have path := returned size ok _ _ _ (width.trans delta.symm) last (lowByte noise lo _ code)
      have guard : ¬(reg lo).toNat ≥ (high fixed (reg len) (reg lo)).toNat := by
        rw [last,fits (by omega)]
        omega
      rw [dispatch,trace]
      simp only [if_neg guard,width,reads,Option.bind_eq_bind,Option.bind_some,List.length_range',
        delta,part,call,if_pos ok,path,drop]
      by_cases success : out.code = 0
      · rw [if_pos success,if_pos success]
        have rest : upperIndex 65535 len lo + ((r :: rs).drop 65535).length = len := by
          rw [List.length_drop,upperIndex]
          omega
        by_cases more : upperIndex 65535 len lo < len
        · simp only [if_pos more,ih rest]
        · have empty : (r :: rs).drop 65535 = [] := List.length_eq_zero_iff.mp (by omega)
          rw [if_neg more,empty,trace]
          simp
      · rw [if_neg success,if_neg success]

def execution (c : Control) (noise : Noise) (s : Totals) (input : List Row) :=
  dispatch c noise input.length (passes c.limit input.length) s 0 input

theorem simulated (size : rows.length < 2^64) (noise : Noise) (s : Totals) :
    execution fixed noise s rows = batches 65535 s rows := by
  rw [execution,lockstep size (Nat.zero_add _),batches,if_pos (by decide)]
  rfl

set_option format.width 200
#print axioms lowByte
#print axioms lockstep
#print axioms simulated
end NiuePay.A64.Deferred.Capture.Projection.Boundary
