import TransferTrace
import TransferImage
import TransferBytesChain

/-!
Materialize the input of each transfer by executing just the earlier
calls and the transfer prefix up to that point. This ties the relative
offset in an allocation to the absolute address used by the byte replay.
-/
namespace NativeProof.TransferExecution
open Arena (State Event)
open ArenaTrace (Groups)
open TransferPlan (Op plan)
open TransferRange (Sample)
open TransferImage (Heap run call effect expire localSource localResult)
open TransferTrace (Reached historyTo)

-- Stop at a transfer, before changing its destination. Consume exactly
-- the allocation events through the observed tick, including those
-- between the preceding operation and this one.
def before (h : Heap) (tick : Nat) (es : List Event) (cut : Nat) :
    List Sample → Option Heap
  | [] => some ((es.take (cut-tick)).foldl expire h)
  | a :: rest => do
    guard (tick ≤ a.tick ∧ a.tick ≤ tick + es.length)
    let next ← effect ((es.take (a.tick-tick)).foldl expire h) a
    before next a.tick (es.drop (a.tick-tick)) cut rest

variable {h last : Heap} {history : List Heap} {calls : Groups}
  {es : List Event} {traces : List (List Sample)} {data : List Sample}
  {i k tick : Nat} {a : Sample}

theorem throughCalls (done : run h calls traces = some (last, history))
    (atCall : calls[i]? = some es) (atTrace : traces[i]? = some data) :
    ∃ prior earlier after, run h (calls.take i) (traces.take i) = some (prior, earlier) ∧
      call prior 0 es data = some after ∧ history[i]? = some after := by
  induction calls generalizing h traces history i with
  | nil => simp at atCall
  | cons e cs ih =>
    cases traces with
    | nil => simp at atTrace
    | cons d ds =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at done
      obtain ⟨next, first, ⟨final, images⟩, rest, eq⟩ := done
      cases eq
      cases i with
      | zero =>
        cases Option.some.inj atCall
        cases Option.some.inj atTrace
        exact ⟨h, [], next, rfl, first, rfl⟩
      | succ i =>
        obtain ⟨prior, earlier, after, past, here, seen⟩ := ih rest atCall atTrace
        refine ⟨prior, next :: earlier, after, ?_, here, seen⟩
        simp [List.take_succ_cons, run, first, past]

theorem throughTransfers (done : call h tick es data = some last)
    (atSample : data[k]? = some a) :
    ∃ old next, before h tick es a.tick (data.take k) = some old ∧ effect old a = some next := by
  induction data generalizing h tick es k with
  | nil => simp at atSample
  | cons b bs ih =>
    rw [call] at done
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
    obtain ⟨_, valid, mid, first, rest⟩ := done
    cases k with
    | zero =>
      cases Option.some.inj atSample
      exact ⟨_, mid, rfl, first⟩
    | succ k =>
      obtain ⟨old, next, earlier, localStep⟩ := ih rest atSample
      refine ⟨old, next, ?_, localStep⟩
      rw [List.take_succ_cons, before]
      simp only [Option.bind_eq_bind, valid, Option.bind_some, first, earlier]

-- Convert an arena extent into a lookup in the shared byte-ownership
-- map at the same instant, including both sides of an overlapping move.
abbrev BytesAt (map : ArenaBytes.Heap) (id off addr n : Nat) :=
  ∀ j, j < n → if id = 0 then map (addr+j) = none
  else ∃ b, map (addr+j) = some b ∧ b.serial = id ∧ addr+j = b.base+off+j

theorem located {s : State} {map : ArenaBytes.Heap} {id off addr n : Nat}
    (rep : ArenaBytes.Represents map s) (bound : TransferRange.Owned s id off addr n) :
    BytesAt map id off addr n := by
  intro j lt
  unfold TransferRange.Owned at bound
  by_cases zero : id = 0
  · rw [if_pos zero] at bound ⊢
    cases seen : map (addr+j) with
    | none => rfl
    | some b =>
      obtain ⟨live, inside⟩ := (rep _ _).mp seen
      have gap := bound.2.2.2 b live
      unfold Arena.Contains at inside
      omega
  rw [if_neg zero] at bound ⊢
  obtain ⟨b, live, name, eq, _, _, bytes⟩ := bound
  exact ⟨b, (rep _ _).mpr ⟨live, (bytes j lt).1⟩, name, by rw [eq]⟩

structure Step (calls : Groups) (i : Nat) (es : List Event) (op : Op) (a : Sample)
    (s : State) (old next : Heap) : Prop where
  reached : Reached calls i es op a s
  input : BytesAt ((historyTo calls i es a.tick).foldl ArenaBytes.applyEvent ArenaBytes.blank)
    op.src op.srcOff a.src a.width
  output : BytesAt ((historyTo calls i es a.tick).foldl ArenaBytes.applyEvent ArenaBytes.blank)
    op.dst op.dstOff a.dst a.width
  executed : effect old a = some next
  read : localSource a = false →
    ∀ j x, a.input[j]? = some x → old.lookup (a.src + j*24) = some x
  written : localResult a = false →
    ∀ j x, a.input[j]? = some x → next.lookup (a.dst + j*24) = some x
  outside : ∀ p, p < a.dst ∨ a.dst + a.width ≤ p → next.lookup p = old.lookup p

def Continuous (calls : Groups) (traces : List (List Sample)) :=
  ∀ (i k : Nat) (ops : List Op) (op : Op), plan[i]? = some ops → ops[k]? = some op →
    ∃ es data a start prior old next mid,
      calls[i]? = some es ∧ traces[i]? = some data ∧ data[k]? = some a ∧
      run [] (calls.take i) (traces.take i) = some (start, prior) ∧
      before start 0 es a.tick (data.take k) = some old ∧ Step calls i es op a mid old next

theorem continuous {stop : List Event} {fields : List (List ArenaFields.Sample)}
    (ranges : TransferTrace.Verified calls traces)
    (images : TransferImage.Verified calls stop traces fields) : Continuous calls traces := by
  obtain ⟨last, history, ran, _⟩ := images
  intro i k ops op pos hit
  obtain ⟨es, data, a, mid, callAt, traceAt, sampleAt, here⟩ := ranges.each i k ops op pos hit
  obtain ⟨start, prior, _, priorRun, done, _⟩ := throughCalls ran callAt traceAt
  obtain ⟨old, next, earlier, step⟩ := throughTransfers done sampleAt
  obtain ⟨read, written, outside⟩ := TransferImage.transfer step
  exact ⟨es, data, a, start, prior, old, next, mid, callAt, traceAt, sampleAt, priorRun, earlier,
    here, located here.bytes here.safe.fromLive, located here.bytes here.safe.toLive,
    step, read, written, outside⟩

run_cmd do
  checkNativeProofAxioms ``throughCalls
  checkNativeProofAxioms ``throughTransfers
  checkNativeProofAxioms ``located
  checkNativeProofAxioms ``continuous

end NativeProof.TransferExecution
