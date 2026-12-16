import LocalWire
import TableC

/-!
Each stdout line from the direct table harness contains a complete
report. Use the finite dictionary of distinct report spellings from the
checked history. Recover each row independently of its position, then
compare the entire ordered list with the Core and C models.
-/
namespace NativeProof.LocalReplyWire
open GetAllocation (Bytes)
open TableReplay (Report reports inputs)
open LocalFrame (Field Row Rows)
open LocalDecimal (encode)

private def text (s : String) : Field := s.toList.map Char.toNat

private def array {α : Type} (f : α → Field) (xs : List α) : Field :=
  [91] ++ List.intercalate [44] (xs.map f) ++ [93]

private def four {α : Type} (v : ObservedHistory.Four α) := [v.a, v.b, v.c, v.d]

private def payload (bs : Bytes) : Field := array (fun n => encode n.toNat) bs

private def previous : Option Bytes → Field
  | none => text "null"
  | some bs => payload bs

private def entry (e : Bytes × Bytes) := array payload [e.1, e.2]

def row (r : Report) : Row :=
  [text "{\"attempts\":" ++ encode r.requests.length ++
   text ",\"requests\":" ++ array encode r.requests ++
   text ",\"reply\":" ++ text (if r.error then "\"error\"" else "\"ok\"") ++
   text ",\"previous\":" ++ previous r.previous ++
   text ",\"buckets\":" ++ array (array entry) (four r.buckets) ++
   text ",\"capacity\":" ++ array encode (four r.capacity) ++ [125]]

private def fits (bs : Bytes) := bs.all fun x => decide (0 ≤ x ∧ x < 256)

-- A single nonzero request accounts for one attempt. Conversion to
-- decimal never clips a negative byte or wraps an out-of-range value.
def valid (r : Report) : Bool :=
  r.requests.length ≤ 1 && r.requests.all (fun n => 0 < n && n ≤ 384) &&
  r.previous.toList.all fits && (four r.capacity).all (· ≤ 8) &&
  (four r.buckets).all (fun chain => chain.all (fun e => fits e.1 && fits e.2))

def rows := reports.map row

-- Compare line numerals rather than repeating the long common JSON
-- prefix for every pair of rows.
private theorem distinct {rs : Rows}
    (codes : (rs.map (LocalWireBytes.pack ∘ LocalFrame.line)).Nodup) : rs.Nodup := by
  induction rs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at codes
    exact List.nodup_cons.mpr ⟨fun mem => codes.1 (List.mem_map_of_mem mem), ih codes.2⟩

theorem inventory :
    rows.length = 35 ∧ (reports.filter (fun r => r.previous.isSome)).length = 16 ∧
    reports.all valid = true ∧ LocalFrame.valid rows = true ∧ rows.Nodup := by
  refine ⟨?_, ?_, ?_, ?_, distinct ?_⟩ <;> decide +kernel

private theorem found {rs : List Report} {r : Report} (unique : (rs.map row).Nodup)
    (mem : r ∈ rs) : rs.find? (fun x => row x == row r) = some r := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | here
    · simp
    · have different : row x ≠ row r := by
        intro eq
        exact unique.1 (eq.symm ▸ List.mem_map_of_mem here)
      simp [different, ih unique.2 here]

def parse (line : Row) := reports.find? (fun x => row x == line)

theorem parse_iff {line : Row} {r : Report} :
    parse line = some r ↔ line = row r ∧ r ∈ reports := by
  constructor
  · intro h
    unfold parse at h
    have eq := List.find?_some h
    exact ⟨(eq_of_beq eq).symm, List.mem_of_find?_eq_some h⟩
  · rintro ⟨rfl, mem⟩
    exact found inventory.2.2.2.2 mem

private def many : Rows → Option (List Report)
  | [] => some []
  | x :: xs => do return (← parse x) :: (← many xs)

private theorem many_iff {xs : Rows} {rs : List Report} :
    many xs = some rs ↔ xs = rs.map row ∧ ∀ r ∈ rs, r ∈ reports := by
  induction xs generalizing rs with
  | nil => cases rs <;> simp [many]
  | cons x xs ih =>
    cases rs <;> simp [many, bind, Option.bind_eq_some_iff, pure, ih, parse_iff] <;> grind

def read (raw : List Nat) := (LocalFrame.read raw).bind many

def check (ns : List Nat) := ns == rows.map (LocalWireBytes.pack ∘ LocalFrame.line)

structure Verified (ns : List Nat) : Prop where
  core : FreshCore.table.bind (fun t => TableReplay.replay t inputs) = some reports
  projected : TableC.run HistoryTable.initial inputs = some reports
  bytes : LocalWire.bytes ns = LocalFrame.render rows
  decoded : ∀ raw, read raw = some reports ↔ raw = LocalWire.bytes ns

theorem verify {ns : List Nat} (ok : check ns = true) : Verified ns := by
  have framed := inventory.2.2.2.1
  have eq : LocalWire.bytes ns = LocalFrame.render rows := by
    rw [eq_of_beq ok, LocalWire.bytes, List.map_map, LocalFrame.render]
    congr 1
    apply List.map_congr_left
    intro r hr
    exact LocalWireBytes.recover (LocalFrame.lineBytes (LocalFrame.rowValid framed hr))
  refine ⟨TableReplay.direct, ?_, eq, ?_⟩
  · have keys : ∀ x ∈ inputs, HistoryTable.keyOK x.key := by
      unfold HistoryTable.keyOK
      decide +kernel
    rw [TableC.histories _ _ HistoryTable.initial_sound keys]
    exact TableReplay.confirmed
  · intro raw
    rw [read, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨xs, parsed, seen⟩
      obtain ⟨rfl, _⟩ := many_iff.mp seen
      exact (LocalFrame.read_iff.mp parsed).1.trans eq.symm
    · rintro rfl
      exact ⟨rows, LocalFrame.read_iff.mpr ⟨eq, framed⟩,
        many_iff.mpr ⟨rfl, fun _ mem => mem⟩⟩

theorem controls :
    previous none = text "null" ∧ previous (some []) = text "[]" ∧
    entry ([0,255],[]) = text "[[0,255],[]]" ∧
    !fits [-1] ∧ !fits [256] ∧
    !valid {TableReplay.r1 with requests := [0]} ∧
    !valid {TableReplay.r1 with requests := [48,48]} := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``parse_iff
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.LocalReplyWire
