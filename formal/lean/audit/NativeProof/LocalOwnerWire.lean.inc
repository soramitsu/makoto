import LocalFrame
import LocalDecimal
import ArenaTrace

/-!
Reconstruct the compact stderr records emitted by payload_observe.c.
One entire JSON object is a single printable field. The enclosing
stream adds the LF and preserves its position among allocation events.
-/
namespace NativeProof.LocalOwnerWire
open LocalFrame (Field validField)
open LocalDecimal (encode)
open PayloadFixture (Arguments arguments)
open PayloadReplay (Call recorded)
open PayloadLedger (Buffers buffers captured)
open TableReplay (Report reports)

private def text (s : String) : Field := s.toList.map Char.toNat

private def optional : Option Nat → Field
  | none => text "null"
  | some n => encode n

private def array {α : Type} (f : α → Field) (xs : List α) : Field :=
  [91] ++ List.intercalate [44] (xs.map f) ++ [93]

private def four {α : Type} (f : α → Field) (v : ObservedHistory.Four α) : Field :=
  array f [v.a, v.b, v.c, v.d]

private def entry (e : Nat × Nat) := array encode [e.1, e.2]

def render (a : Arguments) (r : Report) (c : Call) (b : Buffers) : Field :=
  text "{\"key\":" ++ encode a.1.1 ++ text ",\"value\":" ++ optional (a.2.map Prod.fst) ++
  text ",\"request\":" ++ encode (r.requests.headD 0) ++ text ",\"grant\":" ++ encode b.grant ++
  text ",\"error\":" ++ text (if c.error then "true" else "false") ++
  text ",\"previous\":" ++ optional c.previous ++
  text ",\"inside\":" ++ array encode c.inside ++ text ",\"caller\":" ++ array encode c.caller ++
  text ",\"retired\":" ++ array encode b.retired ++ text ",\"buckets\":" ++ four (array entry) c.buckets ++
  text ",\"storage\":" ++ four encode b.storage ++ [125]

def assemble (rs : List Report) (cs : List Call) :=
  List.zipWith (fun ar cb => render ar.1 ar.2 cb.1 cb.2) (arguments.zip rs) (cs.zip buffers)

def calls : List Field := assemble reports recorded.calls

def renderCleanup (all payload : List Nat) : Field :=
  text "{\"cleanup\":" ++ array encode all ++ text ",\"payload_cleanup\":" ++ array encode payload ++ [125]

def cleanup : Field :=
  renderCleanup (captured.get ⟨35, by decide +kernel⟩)
    (recorded.payload_cleanup.get ⟨35, by decide +kernel⟩)

-- No list is truncated by the zips. An absent request alone uses zero
-- and the observer's single request slot never loses a second request.
theorem aligned :
    arguments.length = 35 ∧ reports.length = 35 ∧ recorded.calls.length = 35 ∧ buffers.length = 35 ∧
    captured.length = 36 ∧ recorded.payload_cleanup.length = 36 ∧
    reports.map Report.error = recorded.calls.map Call.error ∧
    ∀ r ∈ reports, r.requests = if r.requests.headD 0 = 0 then [] else [r.requests.headD 0] := by
  decide +kernel

theorem count : calls.length = 35 := by
  obtain ⟨a, r, c, b, _⟩ := aligned
  simp [calls, assemble, List.length_zipWith, a, r, c, b]

theorem replay :
    ∃ rs steps, TableReplay.replay HistoryTable.initial TableReplay.inputs = some rs ∧
      PayloadPredict.run PayloadFixture.supply 0 HistoryTable.initial (fun _ => [])
        TableReplay.inputs rs = some steps ∧
      assemble rs (PayloadReplay.observe steps).calls = calls ∧
      (PayloadReplay.observe steps).payload_cleanup[35]? = some [] := by
  obtain ⟨steps, ran, same⟩ := PayloadReplay.observed
  refine ⟨reports, steps, TableReplay.confirmed, ran, ?_⟩
  rw [same]
  exact ⟨rfl, by decide +kernel⟩

theorem finalStop :
    let ids := [2, 28, 6, 8]
    captured[35]? = some ids ∧ ArenaTrace.exits[35]? = some (ids.map ArenaTrace.Action.free) ∧
    recorded.payload_cleanup[35]? = some [] ∧ cleanup = renderCleanup ids [] := by
  decide +kernel

theorem framed : calls.all validField = true ∧ validField cleanup = true := by
  decide +kernel

theorem controls :
    optional none ≠ optional (some 0) ∧
    array entry [(0, 12), (42, 0)] = text "[[0,12],[42,0]]" ∧
    cleanup = text "{\"cleanup\":[2,28,6,8],\"payload_cleanup\":[]}" ∧
    cleanup ≠ renderCleanup [] [2, 28, 6, 8] := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``aligned
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``finalStop
  checkNativeProofAxioms ``framed
  checkNativeProofAxioms ``controls

end NativeProof.LocalOwnerWire
