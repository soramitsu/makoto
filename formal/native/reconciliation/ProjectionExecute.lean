import ProjectionBacking
import ProjectionRead

/-!
An executable model with reusable physical columns. Refilling takes
typed inputs. Only a fresh decode from the installed byte memory supplies
rows to the previously decoded Makoto batch. The decode is a logical
snapshot of the live inputs and does not specify allocation of a row list.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch ColumnMemory
open DeltaStream (Report shape observe)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def recoverRows (m : Memory) (b : Bases) : Nat → Nat → Option (List Row)
  | 0, _ => some []
  | n+1, i => do
    let row ← readRow m b 0 (BitVec.ofNat 64 i)
    let rest ← recoverRows m b n (i+1)
    return row :: rest

private theorem recover {m : Memory} {b : Bases} (rs : List Receipt) (i : Nat)
    (reads : ∀ k, ∀ h : k < rs.length,
      readRow m b 0 (BitVec.ofNat 64 (i+k)) = some (project rs[k])) :
    recoverRows m b rs.length i = some (rs.map project) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rest ih =>
    have head := reads 0 (by simp)
    rw [Nat.add_zero] at head
    have tail := ih (i+1) (by
      intro k hk
      rw [show i+1+k = i+(k+1) by omega]
      exact reads (k+1) (by simpa))
    rw [List.length_cons, recoverRows, head]
    simp only [Option.bind_eq_bind, Option.bind_some, tail, List.map_cons]
    rfl

variable {v out : Vectors} {rs : List Receipt} {b : Bases} {width : Nat}

theorem snapshot (ok : Reused v out rs) (room : ∀ c, c < 8 → rs.length ≤ (v c).cap)
    (space : Allocated v b) (short : rs.length ≤ 65535) (m : Memory) :
    recoverRows (heap out b m) b (out 0).len 0 = some (rs.map project) := by
  rw [ok.size 0 (by decide)]
  apply recover
  intro k hk
  rw [Nat.zero_add]
  exact (readable ok room space short m k hk).read

def process (width : Nat) (b : Bases) :
    Nat → Totals → Nat → List Receipt → Vectors → Memory → Option Report
  | _, s, offset, [], _, _ => some ⟨s,offset,0⟩
  | 0, _, _, _ :: _, _, _ => none
  | fuel+1, s, offset, r :: rest, old, m => do
    let next ← refill old ((r :: rest).take width)
    let live := heap next b m
    let n := (next 0).len
    let rows ← recoverRows live b n 0
    let result ← Linked.call (shape n) s rows
    if result.code = 0 then
      process width b fuel result.totals (offset+n) ((r :: rest).drop n) next live
    else
      some ⟨result.totals,offset+result.accepted.toNat,result.code⟩

def roomFor (width : Nat) (rs : List Receipt) (v : Vectors) :=
  ∀ c, c < 8 → min width rs.length ≤ (v c).cap

theorem processEq (limit : width ≤ 65535) (fuel : Nat)
    (space : Allocated v b) (room : roomFor width rs v)
    (s : Totals) (start : Nat) (m : Memory) :
    process width b fuel s start rs v m = loop width fuel s start (rs.map project) := by
  induction fuel generalizing s start rs v m with
  | zero => cases rs <;> rfl
  | succ fuel ih =>
    cases rs with
    | nil => rfl
    | cons r rest =>
      let part := (r :: rest).take width
      have fits : ∀ c, c < 8 → part.length ≤ (v c).cap := by
        intro c hc
        rw [List.length_take]
        exact room c hc
      have short : part.length ≤ 65535 := Nat.le_trans (List.length_take_le _ _) limit
      obtain ⟨next, filled, ok⟩ := refilled v part fits
      have snap := snapshot ok fits space short m
      have more : roomFor width ((r :: rest).drop width) next := by
        intro c hc
        rw [ok.capacity c hc, List.length_drop]
        have bound := room c hc
        omega
      have drop : (r :: rest).drop part.length = (r :: rest).drop width := by
        by_cases h : width ≤ (r :: rest).length
        · rw [List.length_take, Nat.min_eq_left h]
        · have le := Nat.le_of_not_ge h
          rw [List.length_take,Nat.min_eq_right le,List.drop_length,List.drop_eq_nil_of_le le]
      have size : (part.map project).length = (shape part.length).kind.toNat := by
        rw [List.length_map, shape, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨actual, call, post, _⟩ := Linked.batch (shape part.length) s (part.map project)
        (fun _ => size)
      have valid : (shape part.length).valid :=
        ⟨by rw [← size, List.length_map]; exact short,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      rw [process, filled, List.map_cons, loop, ← List.map_cons, ← List.map_take, ← List.map_drop]
      rw [ok.size 0 (by decide)] at snap
      dsimp only [part] at snap call drop
      simp only [Option.bind_eq_bind, Option.bind_some, ok.size 0 (by decide), part,
        List.length_map, snap, call, drop]
      by_cases success : actual.code = 0
      · have len := ((post.shape.resolve_left (fun h => h.1 valid)).2.bounds.2.2).mp success
        rw [List.length_map] at len
        rw [if_pos success, if_pos success, len]
        exact ih (reusable ok space) more _ _ _
      · rw [if_neg success, if_neg success]

/-- Invalid widths return the shape status before the first receipt.
Valid calls start with a successful reservation in each column. -/
def record (width : Nat) (b : Bases) (s : Totals) (rs : List Receipt)
    (old : Vectors) (m : Memory) : Option Report :=
  if 0 < width ∧ width ≤ 65535 then
    process width b (passes width rs.length) s 0 rs old m
  else some ⟨s,0,7⟩

theorem invalid (bad : width = 0 ∨ 65535 < width) (s : Totals) (m : Memory) :
    record width b s rs v m = some ⟨s,0,7⟩ := if_neg (by omega)

theorem implemented (positive : 0 < width) (limit : width ≤ 65535)
    (space : Allocated v b) (room : roomFor width rs v) (s : Totals) (m : Memory) :
    record width b s rs v m = stream width s (rs.map project) := by
  rw [record, if_pos ⟨positive,limit⟩, processEq limit _ space room, stream,
    if_pos ⟨positive,limit⟩, List.length_map]

#print axioms snapshot
#print axioms processEq
#print axioms invalid
#print axioms implemented
end NiuePay.A64.Deferred.Capture.Projection
