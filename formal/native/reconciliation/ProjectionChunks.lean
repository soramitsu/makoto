import DeferredLinked

/-!
Submit a nonempty bounded slice to the linked batch at each step.
Stop on its first refusal, adding only the committed local prefix.
The global index is a natural number. Conversion to a machine word
in the prefix and retry theorems requires a representable input size.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch
open DeltaStream (shape Report observe)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def loop (width : Nat) : Nat → Totals → Nat → List Row → Option Report
  | _, s, k, [] => some ⟨s,k,0⟩
  | 0, _, _, _ :: _ => none
  | fuel+1, s, k, r :: rs => do
    let part := (r :: rs).take width
    let out ← Linked.call (shape part.length) s part
    let next := k + out.accepted.toNat
    if out.code = 0 then loop width fuel out.totals next ((r :: rs).drop width)
    else some ⟨out.totals,next,out.code⟩

def passes (width n : Nat) := (n + width - 1) / width

def stream (width : Nat) (s : Totals) (rows : List Row) : Option Report :=
  if 0 < width ∧ width ≤ 65535 then loop width (passes width rows.length) s 0 rows
  else none

variable {s t : Totals} {k width : Nat} {rows : List Row} {report : Report}

theorem passBound (positive : 0 < width) (n : Nat) :
    n ≤ passes width n * width ∧ passes width n * width < n + width := by
  unfold passes
  rw [Nat.mul_comm]
  have := Nat.div_add_mod (n + width - 1) width
  have := Nat.mod_lt (n + width - 1) positive
  omega

private theorem issued (s : Totals) (part : List Row) (small : part.length ≤ 65535) :
    ∃ out, Linked.call (shape part.length) s part = some out ∧ Exact step s part out := by
  have size : part.length = (shape part.length).kind.toNat := by
    change part.length = (BitVec.ofNat 64 part.length).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have valid : (shape part.length).valid :=
    ⟨size ▸ small,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨out,call,post,_⟩ := Linked.batch _ s part (fun _ => size)
  exact ⟨out,call,(post.shape.resolve_left (fun h => h.1 valid)).2⟩

/-- The call uses the true length of the last slice, including a short
final slice. The fuel bound covers all calls even if every row commits. -/
theorem covered (small : width ≤ 65535) (fuel : Nat)
    (enough : rows.length ≤ fuel * width) :
    loop width fuel s k rows = some (observe s k rows) := by
  induction fuel generalizing rows s k with
  | zero =>
    rw [Nat.zero_mul] at enough
    cases List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    rfl
  | succ fuel ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      have next : ((r :: rs).drop width).length ≤ fuel * width := by
        rw [Nat.succ_mul] at enough
        rw [List.length_drop]
        omega
      have bound := Nat.le_trans (List.length_take_le width (r :: rs)) small
      obtain ⟨out,call,post⟩ := issued s _ bound
      have join := DeltaStream.extend post k ((r :: rs).drop width)
      rw [List.take_append_drop] at join
      rw [loop,join]
      simp only [call, Option.bind_eq_bind, Option.bind_some]
      split
      · exact ih next
      · rfl

theorem streamEq (positive : 0 < width) (small : width ≤ 65535)
    (opening : Totals) (input : List Row) :
    stream width opening input = some (observe opening 0 input) := by
  rw [stream,if_pos ⟨positive,small⟩]
  exact covered small _ (passBound positive _).1

theorem streamed (opening : Totals) (input : List Row) :
    stream 65535 opening input = some (observe opening 0 input) :=
  streamEq (by decide) (by decide) opening input

/-- When the whole list fits a single linked call, its exact return
agrees with streaming at any supported width. -/
theorem oneCall (positive : 0 < width) (small : width ≤ 65535)
    (size : rows.length ≤ 65535) :
    ∃ out, Linked.call (shape rows.length) s rows = some out ∧
      stream width s rows = some ⟨out.totals,out.accepted.toNat,out.code⟩ := by
  obtain ⟨out,call,post⟩ := issued s rows size
  refine ⟨out,call,?_⟩
  have same := DeltaStream.extend post 0 []
  rw [List.append_nil, Nat.zero_add] at same
  rw [streamEq positive small, same]
  split
  · rename_i ok
    rw [observe,ok]
  · rfl

theorem limits (opening : Totals) (input : List Row) :
    stream 0 opening input = none ∧ stream 65536 opening input = none ∧
    Linked.call (shape 65536) opening input = some ⟨opening,0,7⟩ ∧
    passes 65535 1000000 = 16 ∧ 1000000 - 15*65535 = 16975 := by
  have bad : ¬(shape 65536).valid := by unfold shape Lengths.valid; decide
  obtain ⟨out,call,post,_⟩ := Linked.batch (shape 65536) opening input (fun h => (bad h).elim)
  obtain ⟨_,rfl⟩ := post.shape.resolve_right (fun h => bad h.1)
  exact ⟨rfl,rfl,call,rfl,rfl⟩

#print axioms passBound
#print axioms covered
#print axioms streamEq
#print axioms streamed
#print axioms oneCall
#print axioms limits
end NiuePay.A64.Deferred.Capture.Projection
