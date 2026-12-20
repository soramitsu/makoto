"""Staged transaction status (kasumi-client src/staged_status.rs:4-21).

decode() parses the whole reply with serde_json::from_slice, with no token
admission and no decode limits, then compares the original reference and the
manifest digest. Every refusal is InvalidResponse or a serde error; the
callers (lib.rs:527-564) return it unnormalised, which this reference reports
as data_loss.

Types: kasumi-types src/atomic.rs:40-180 (StagedManifest, StagedTransactionRef,
StagedOutcome internally tagged by "state", StagedTransactionStatus with the
required nullable expires_at_ms), src/lib.rs:87-216 (Error, ErrorCode),
src/lib.rs:936-940 (WriteReceipt, unknown fields ignored). The outcome is read
through serde's buffered Content (serde private/de.rs:816-887, 1126-1480).
"""

import hashlib

from common import DATA_LOSS, INVALID_ARGUMENT, OK, Refused
import sjson
from sjson import (REQUIRED, SerdeError, t_content_enum, t_map, t_option, t_seq, t_set, t_str,
                   t_struct, t_tagged, t_u64, t_unit_enum, t_usize)

ERROR_CODES = (
    "INVALID_ARGUMENT", "UNAUTHORIZED", "FORBIDDEN", "NOT_FOUND", "ALREADY_EXISTS",
    "CONFLICT", "SCHEMA_VIOLATION", "QUOTA_EXCEEDED", "RESOURCE_EXHAUSTED",
    "INDEX_REQUIRED", "CURSOR_EXPIRED", "UNAVAILABLE", "UNKNOWN_OUTCOME", "CORRUPTION",
    "SEALED", "AUDIT_UNAVAILABLE",
)

t_scope = t_struct([("tenant", t_str, REQUIRED), ("incarnation", t_str, REQUIRED),
                    ("principal", t_str, REQUIRED)], True)
t_reference = t_struct([("scope", t_scope, REQUIRED), ("transaction_id", t_str, REQUIRED),
                        ("manifest_digest", t_str, REQUIRED)], True)
t_manifest = t_struct([
    ("chunk_digests", t_seq(t_str), REQUIRED),
    ("encoded_chunk_bytes", t_usize, REQUIRED),
    ("operation_count", t_usize, REQUIRED),
    ("read_assertion_count", t_usize, REQUIRED),
    ("read_collections", t_set(t_str), REQUIRED),
    ("write_collections", t_set(t_str), REQUIRED),
], True)
t_receipt = t_struct([("revision", t_u64, REQUIRED), ("versions", t_map(t_u64), REQUIRED)], False)
t_error = t_struct([("code", t_unit_enum(ERROR_CODES), REQUIRED), ("message", t_str, REQUIRED)], False)
t_outcome = t_tagged("state", {
    "uploading": None,
    "finished": [("outcome", t_content_enum({"Ok": t_receipt, "Err": t_error}), REQUIRED)],
    "aborted": [("receipt", t_receipt, REQUIRED)],
    "expired": [("receipt", t_receipt, REQUIRED)],
}, True)
t_status = t_struct([
    ("transaction", t_reference, REQUIRED),
    ("manifest", t_manifest, REQUIRED),
    ("received_chunks", t_seq(t_usize), REQUIRED),
    ("expires_at_ms", t_option(t_u64), REQUIRED),  # required_expiry: no default
    ("outcome", t_outcome, REQUIRED),
], True)


def manifest_tree(m):
    return ("struct", "StagedManifest", [
        ("chunk_digests", ("seq", [("str", d) for d in m["chunk_digests"]])),
        ("encoded_chunk_bytes", ("u64", m["encoded_chunk_bytes"])),
        ("operation_count", ("u64", m["operation_count"])),
        ("read_assertion_count", ("u64", m["read_assertion_count"])),
        ("read_collections", ("seq", [("str", c) for c in m["read_collections"]])),
        ("write_collections", ("seq", [("str", c) for c in m["write_collections"]])),
    ])


def staged_digest(tree):
    """atomic.rs:237-262: SHA-256 and length of the compact serde_json bytes."""
    data = sjson.json_bytes(tree)
    return hashlib.sha256(data).hexdigest(), len(data)


def staged_decode(response_json, expected_reference_json):
    """(outcome,). The expected reference is the caller's typed value."""
    try:
        try:
            expected = sjson.from_slice(expected_reference_json, t_reference)
        except SerdeError:
            raise Refused(INVALID_ARGUMENT)
        try:
            status = sjson.from_slice(response_json, t_status)
        except SerdeError:
            raise Refused(DATA_LOSS)
        if status["transaction"] != expected:
            raise Refused(DATA_LOSS)
        if staged_digest(manifest_tree(status["manifest"]))[0] != expected["manifest_digest"]:
            raise Refused(DATA_LOSS)
        return (OK,)
    except Refused as refused:
        return (refused.outcome,)
