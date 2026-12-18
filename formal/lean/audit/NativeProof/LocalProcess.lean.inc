import LocalWireJoined
import LocalStreams
import LocalReplyWire
import LocalLookupPlan

/-!
Check all five outputs of one direct-table process. The two lookup
implementations share frames. The caller's independently computed
cursor determines the same first match as the generated search and
its reservation plan gives exactly the requests in the stdout reports.
-/
namespace NativeProof.LocalProcess
open LocalWire (Rows bytes)
open LocalWireLookup (lookup marker fromShared)
open LocalWireTransfer (transfer)
open LocalCaller (plan Observation)
open TableReplay (reports)

structure Files where
  arena : List Nat
  search : List Nat
  reply : List Nat
  shared : List Nat
  lookup : List Nat

def unpack (f : Files) : Files :=
  ⟨bytes f.arena, bytes f.search, bytes f.reply, bytes f.shared, bytes f.lookup⟩

structure Run where
  base : Option Nat
  calls : ArenaTrace.Groups
  stop : List Arena.Event
  samples : LocalArenaGroups.Samples
  frames : List PlainTrace.Frame
  answers : List (Option Nat)
  headers : List HeaderTrace.Capture
  locals : List LocalPorts.Samples
  moves : List LocalPorts.Data
  frees : List (List ReleaseSite.Sample)

def Matches (raw : Files) (r : Run) (ms rs : Rows) :=
  LocalStreams.readArena raw.arena = some (r.base, r.calls, r.stop, r.samples) ∧
  LocalSearchRead.read raw.search = some (r.frames, r.answers) ∧
  LocalReplyWire.read raw.reply = some reports ∧
  LocalWireShape.read .shared raw.shared = some ms ∧
  LocalWireShape.read .lookup raw.lookup = some rs

structure Verified (f : Files) (r : Run) : Prop where
  execution : PlainReplay.Verified r.calls r.stop r.frames
  continuity : PlainOrigin.Continuous r.samples r.frames
  replies : LocalReplyWire.Verified f.reply
  results : plan.map Observation.index = r.answers
  requests : plan.map Observation.requests = reports.map TableReplay.Report.requests
  decoded : ∃ ms rs,
    transfer r.headers r.locals r.moves r.frees = some ms ∧
    lookup r.frames r.locals = some rs ∧
    ms.length = 1523 ∧ rs.length = 379 ∧
    (ms.filterMap fromShared).map some = rs.map marker ∧
    ∀ raw, Matches raw r ms rs ↔ raw = unpack f

theorem verify {f : Files} {r : Run}
    (a : LocalStreams.Verified f.arena f.search r.base r.calls r.stop r.samples r.frames r.answers)
    (b : LocalReplyWire.Verified f.reply)
    (c : LocalWireJoined.Verified f.shared f.lookup
      (transfer r.headers r.locals r.moves r.frees) (lookup r.frames r.locals)) :
    Verified f r := by
  obtain ⟨_, search, _⟩ := a.searchLog
  have answers : r.answers = PlainDecision.choices := by
    unfold LocalSearchWire.search at search
    split at search
    · rename_i validated
      exact validated.2
    · contradiction
  obtain ⟨index, requests, _⟩ := LocalLookupPlan.schedule
  obtain ⟨ms, rs, first, second, shared, queries, size, count, aligned⟩ := c
  refine ⟨a.execution, a.continuity, b, index.trans answers.symm, requests,
    ms, rs, first, second, size, count, aligned, ?_⟩
  intro raw
  cases raw
  simp only [Matches, a.groups, a.frames, b.decoded, shared, queries, unpack, Files.mk.injEq]

run_cmd checkNativeProofAxioms ``verify

end NativeProof.LocalProcess
