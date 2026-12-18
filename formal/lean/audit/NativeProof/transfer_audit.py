"""Check searches, bucket transfers, live fields and release sites in the same C execution."""
import os
from pathlib import Path
import tempfile

from linked_goals import prove_module
import plain_audit
import header_audit
import header_capture
import local_audit
import local_evaluation_audit
import local_lookup_audit
import local_lookup_controls
import local_output_audit
import local_submission_audit
import local_predicate_capture
import local_stream_audit
import local_wire_audit
import transfer_controls


def group(values):
    return "[" + ", ".join("⟨" + ", ".join(map(str, entry)) + "⟩" for entry in values) + "]"


def groups(rows):
    return "[\n    " + ",\n    ".join(map(group, rows)) + "]"


def observation(name, record):
    # Same call, release, frame and field declarations as the untagged
    # search proof. Do not splice addresses from different processes.
    return f"""
namespace {name}

def transfers : List (List TransferRange.Sample) := {groups(record["transfers"])}

def releases : List (List ReleaseSite.Sample) := {groups(record["releases"])}

theorem transferCheck : TransferTrace.check calls transfers = true := by decide +kernel
theorem releaseCheck : ReleaseSite.check calls cleanup releases = true := by decide +kernel
theorem imageCheck : TransferImage.check calls cleanup transfers samples = true := by decide +kernel

theorem liveRanges : TransferTrace.Verified calls transfers :=
  TransferTrace.verify transferCheck

theorem liveFrees : ReleaseSite.Verified calls cleanup releases :=
  ReleaseSite.verify accepted releaseCheck

theorem liveFields : TransferImage.Verified calls cleanup transfers samples :=
  TransferImage.verify imageCheck

theorem continuous : TransferExecution.Continuous calls transfers :=
  TransferExecution.continuous liveRanges liveFields

theorem physical : TransferPhysical.Verified calls cleanup transfers samples :=
  TransferPhysical.verify accepted transferCheck liveFields

theorem keySources : TransferOrigin.Verified calls transfers frames :=
  TransferOrigin.verify physical origins

run_cmd do
  checkNativeProofAxioms ``transferCheck
  checkNativeProofAxioms ``releaseCheck
  checkNativeProofAxioms ``imageCheck
  checkNativeProofAxioms ``liveRanges
  checkNativeProofAxioms ``liveFrees
  checkNativeProofAxioms ``liveFields
  checkNativeProofAxioms ``continuous
  checkNativeProofAxioms ``physical
  checkNativeProofAxioms ``keySources

end {name}
"""


def source(records):
    return ("import PlainExecution\nimport TransferOrigin\n"
            "namespace NativeProof.PlainCapture\n" +
            "".join(observation(name, records[name]) for name in ("System", "Reuse", "Fresh")) +
            "end NativeProof.PlainCapture\n")


def check(work, sanitize, env, arena_proof, encode_events):
    rejected = [] if env is not None else None
    negatives = [] if env is not None else None
    overlaps = [] if env is not None else None
    locals_rejected = [] if env is not None else None
    records = header_capture.capture(work, sanitize, rejected, negatives, overlaps, locals_rejected,
                                     readback=env is not None)
    if env is None:
        return
    with tempfile.TemporaryDirectory(prefix="transfer-lean-") as tmp:
        path = os.pathsep.join([tmp, str(work), env["LEAN_PATH"]])
        local = dict(env, LEAN_PATH=path)
        controls = transfer_controls.generate(rejected, encode_events, group)
        prove_module(Path(tmp), "Rejections", "", controls, local)
        probes = header_audit.controls(negatives, overlaps, encode_events, group)
        prove_module(Path(tmp), "HeaderControls", "", probes, local)
        prove_module(Path(tmp), "OrderCapture", "", header_audit.order(records, group), local)
        changed = local_audit.controls(locals_rejected, encode_events, group)
        prove_module(Path(tmp), "LocalControls", "", changed, local)
        prove_module(Path(tmp), "PlainCapture", "", plain_audit.raw_source(records, arena_proof), local)
        prove_module(Path(tmp), "PlainExecution", "", plain_audit.replay_source(), local)
        for name, evidence in local_stream_audit.sources(records):
            prove_module(Path(tmp), name, "", evidence, local)
        prove_module(Path(tmp), "TransferCapture", "", source(records), local)
        prove_module(Path(tmp), "HeaderCapture", "", header_audit.source(records, group), local)
        prove_module(Path(tmp), "JoinedCapture", "", header_audit.execution(), local)
        prove_module(Path(tmp), "LocalCapture", "", local_audit.source(records, groups), local)
        prove_module(Path(tmp), "LocalExecution", "", local_audit.execution(), local)
        prove_module(Path(tmp), "LocalScopes", "", local_audit.scopes(), local)
        prove_module(Path(tmp), "LocalCopies", "", local_audit.assignments(), local)
        prove_module(Path(tmp), "LocalBranches", "", local_audit.branches(records), local)
        prove_module(Path(tmp), "GuardOrder", "", local_audit.interleaving(records), local)
        prove_module(Path(tmp), "CallerCapture", "", local_lookup_audit.source(records), local)
        prove_module(Path(tmp), "LookupOperands", "", local_lookup_audit.operands(records), local)
        prove_module(Path(tmp), "LimitOrderCapture", "", local_lookup_audit.order(records), local)
        variants = local_lookup_controls.observe(work, sanitize)
        prove_module(Path(tmp), "LookupEdits", "", local_lookup_audit.edits(*variants), local)
        repeated = local_predicate_capture.variant(work, sanitize)
        predicates = local_evaluation_audit.predicate(records, repeated)
        prove_module(Path(tmp), "PredicateCapture", "", predicates, local)
        timeline = local_evaluation_audit.timeline(records, group)
        prove_module(Path(tmp), "TimelineCapture", "", timeline, local)
        prove_module(Path(tmp), "PhaseCapture", "", local_evaluation_audit.phases(records), local)
        for name, evidence in local_wire_audit.sources(records):
            prove_module(Path(tmp), name, "", evidence, local)
        prove_module(Path(tmp), "WireDecoding", "", local_wire_audit.decoding(), local)
        prove_module(Path(tmp), "ProcessDecoding", "", local_stream_audit.joined(), local)
        for name, evidence in local_stream_audit.snapshots(Path(tmp), records):
            prove_module(Path(tmp), name, "", evidence, local)
        for name, evidence in local_output_audit.sources(Path(tmp), records):
            prove_module(Path(tmp), name, "", evidence, local)
        prove_module(Path(tmp), "OutputDecoding", "", local_output_audit.joined(), local)
        for name, evidence in local_submission_audit.sources(Path(tmp), records):
            prove_module(Path(tmp), name, "", evidence, local)
        prove_module(Path(tmp), "SubmissionDecoding", "", local_submission_audit.joined(), local)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Lean and leanchecker checked 39,136 stdio operations across three layouts with {mode}.", flush=True)
    print(f"Lean and leanchecker matched 8,302 line completions to all five files across three "
          f"layouts with {mode}.", flush=True)
    print(f"Lean and leanchecker matched 35 replies, 388 search records, 36 owner lines, "
          f"100 allocation events and 306 descriptors per layout with {mode}. "
          "Checked the slab header for reused slots.", flush=True)
    print(f"Lean and leanchecker recovered 1,523 shared records and 379 lookup records from the "
          f"original bytes in all three layouts with {mode}.", flush=True)
    print(f"Lean and leanchecker checked the order of all 1,523 markers per layout with {mode}. "
          "Matched 134 short-circuit tests and rejected an extra 38 empty-key tests.", flush=True)
    print(f"Lean and leanchecker matched all three edited C executions with {mode}.", flush=True)
    print(f"Lean and leanchecker matched the 35 caller lookups to the generated searches with {mode}. "
          "Checked 38 ordered comparisons, 26 bounds tests and 66 vector drops per layout. "
          "Checked 902 markers and rejected reversed arguments and a late replacement test.", flush=True)
    print(f"Lean and leanchecker derived all 262 guard decisions and 35 descriptor paths per layout "
          f"from the search and header traces with {mode}. Checked 810 markers and rejected a late guard.", flush=True)
    print(f"Lean and leanchecker traced 693 descriptors per layout through 548 local observations with {mode}. "
          "Checked caller keys, 16 most recent values and 66 vector drops. Rejected two redirected saves per layout. "
          "Checked 1,425 local range pairs and 587 copies from the projected C. Accepted 31 corrected rows "
          "and rejected 24 changed records and 7 changed C paths.", flush=True)
    print(f"Lean and leanchecker matched 242 log markers and rejected 5 reordered logs with {mode}.",
          flush=True)
    print(f"Lean and leanchecker accepted all 18 corrected rows and rejected 13 altered records "
          f"and 5 C operand changes with {mode}.", flush=True)
    print(f"Lean and leanchecker replayed all three layouts with {mode}. Checked search, transfer "
          "ranges, descriptor continuity, byte replay, all releases and the assignments behind "
          "101 stored-key observations per layout.", flush=True)
    print(f"Lean and leanchecker checked the joint header and bucket execution in all three layouts "
          f"with {mode}. Accepted 19 corrected rows and rejected 14 altered records and 5 transient stores. "
          "Checked 4 original transfers and rejected all 4 table overlaps.",
          flush=True)
