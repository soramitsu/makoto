"""Snapshot request admission and reply checks (kasumi-client src/snapshot_decode).

Order of every entry point, as the Rust runs it:
  1. the caller's typed inputs (request JSON read with stock serde; a value
     the Rust types cannot hold is invalid_argument, see README of the protocol
     in diff.py),
  2. SnapshotReadOptions::admit (resources.rs:132-147): nil expected
     incarnation -> invalid_argument, then ClientDecodeLimits (resources.rs:95-120),
  3. prepare_* (mod.rs:91-197) with encode (mod.rs:22-72, request.rs) and
     Expected::read (semantic.rs:41-90),
  4. transport size checks of the reply envelope (transport.rs:104-133, 166-192),
  5. tokens::admit (tokens.rs:39-72),
  6. Expected::decode = validate then build (semantic.rs:91-336).

Deadlines and cancellation (call.check()) are ignored.
"""

from common import (DATA_LOSS, EXHAUSTED, INVALID_ARGUMENT, OK, U64_MAX, Refused,
                    check_limits, json_envelope)
import query
import sjson
import tokens
from sjson import (NONE, REQUIRED, SerdeError, t_option, t_raw, t_seq, t_str, t_struct,
                   t_u64, t_f32)

# ---------------------------------------------------------------------------
# Types
# ---------------------------------------------------------------------------

t_document_key = t_struct([("collection", t_str, REQUIRED), ("id", t_str, REQUIRED)], True)
t_time_bounds = t_struct([("not_before_ms", t_u64, REQUIRED),
                          ("not_after_ms", t_u64, REQUIRED)], True)
t_read_request = t_struct([
    ("documents", t_seq(t_document_key), REQUIRED),
    ("queries", t_seq(query.t_query_request), REQUIRED),
    ("time_bounds", t_option(t_time_bounds), REQUIRED),  # require_explicit_option
], True)
t_lease = t_struct([
    ("lease_id", t_str, REQUIRED), ("revision", t_u64, REQUIRED),
    ("incarnation", t_str, REQUIRED), ("policy_epoch", t_u64, REQUIRED),
    ("schema_epoch", t_u64, REQUIRED), ("ttl_ms", t_u64, REQUIRED),
], True)

# semantic.rs:352-411
t_read_outer = t_struct([
    ("revision", t_u64, REQUIRED), ("incarnation", t_str, REQUIRED),
    ("policy_epoch", t_u64, REQUIRED), ("schema_epoch", t_u64, REQUIRED),
    ("trusted_leader_time_ms", t_option(t_u64), REQUIRED),
    ("collection_epochs", t_raw, REQUIRED), ("documents", t_raw, REQUIRED),
    ("queries", t_raw, REQUIRED),
], True)
t_point = t_struct([("key", t_document_key, REQUIRED), ("document", t_option(t_raw), NONE)], True)
t_document = t_struct([("id", t_str, REQUIRED), ("version", t_u64, REQUIRED),
                       ("body", t_raw, REQUIRED)], True)
t_row = t_struct([("id", t_str, REQUIRED), ("version", t_u64, REQUIRED),
                  ("body", t_raw, REQUIRED), ("score", t_option(t_f32), NONE)], True)
t_query_result = t_struct([("revision", t_u64, REQUIRED), ("rows", t_raw, REQUIRED),
                           ("aggregates", t_raw, REQUIRED), ("cursor", t_option(t_str), NONE)], True)
t_scan_outer = t_struct([
    ("snapshot", t_lease, REQUIRED), ("collection", t_str, REQUIRED),
    ("data_epoch", t_u64, REQUIRED), ("documents", t_raw, REQUIRED),
    ("next_after_id", t_option(t_str), NONE),
], True)
t_epochs = sjson.t_map(t_u64)

# ---------------------------------------------------------------------------
# Serialisation trees of the requests that are encoded
# ---------------------------------------------------------------------------


def key_tree(k):
    return ("struct", "DocumentKey", [("collection", ("str", k["collection"])), ("id", ("str", k["id"]))])


def read_request_tree(r):
    tb = r["time_bounds"]
    bounds = ("none",) if tb is None else ("some", ("struct", "ReadTimeBounds", [
        ("not_before_ms", ("u64", tb["not_before_ms"])),
        ("not_after_ms", ("u64", tb["not_after_ms"]))]))
    return ("struct", "ReadSnapshotRequest", [
        ("documents", ("seq", [key_tree(k) for k in r["documents"]])),
        ("queries", ("seq", [query.query_tree(q) for q in r["queries"]])),
        ("time_bounds", bounds)])


def open_tree(ttl_ms):
    return ("struct", "OpenSnapshotLease", [("ttl_ms", ("u64", ttl_ms))])


def points_tree(lease_id, documents):
    return ("struct", "Request", [("lease_id", ("str", lease_id)),
                                  ("documents", ("seq", [key_tree(k) for k in documents]))])


def scan_tree(lease_id, collection, after_id, limit):
    return ("struct", "Request", [
        ("lease_id", ("str", lease_id)), ("collection", ("str", collection)),
        ("after_id", ("none",) if after_id is None else ("some", ("str", after_id))),
        ("limit", ("u64", limit))])


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def caller_incarnation(text):
    """SnapshotReadOptions::expected_incarnation (resources.rs:133-135)."""
    raw = sjson.uuid_parse(text) if isinstance(text, str) else None
    if raw is None or raw == bytes(16):
        raise Refused(INVALID_ARGUMENT)
    return raw


def expected_incarnation(text, expected):
    """semantic.rs:341-343."""
    return sjson.canonical_non_nil(text) and sjson.uuid_parse(text) == expected


def typed(node, t):
    """serde_json::from_str of a RawValue: a fresh deserializer (depth 0)."""
    try:
        return t(node, "d", 0)
    except SerdeError:
        raise Refused(DATA_LOSS)


def parse_reply(data, t):
    try:
        return sjson.from_slice(data, t)
    except SerdeError:
        raise Refused(DATA_LOSS)


def array(node, maximum, excess=None):
    """semantic.rs:413-468. Elements stay raw; one past `maximum` fails."""
    if node.kind != "arr":
        raise Refused(DATA_LOSS)
    if len(node.items) > maximum:
        raise Refused(excess or DATA_LOSS)
    return node.items


def raw(data, node):
    return data[node.start:node.end]


def literal(data, node, limits):
    tokens.literal_raw(raw(data, node), limits)


def key_of(k):
    return (k["collection"], k["id"])


def utf8(text):
    return text.encode("utf-8", "surrogatepass")


def text_arg(value):
    """A caller &str given as bytes."""
    if isinstance(value, str):
        return value
    try:
        return bytes(value).decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(INVALID_ARGUMENT)


def int_arg(value):
    if not isinstance(value, int) or not 0 <= value <= U64_MAX:
        raise Refused(INVALID_ARGUMENT)
    return value


# ---------------------------------------------------------------------------
# Expected::read and the validators
# ---------------------------------------------------------------------------

def expected_read(request, limits):
    """semantic.rs:41-90. Returns (points, bounds, time_bounds)."""
    docs, queries = request["documents"], request["queries"]
    if len(docs) + len(queries) > limits.max_rows or any(
            q["cursor"] is not None or (query.result_limit(q) is not None
                                        and query.result_limit(q) > limits.max_rows)
            for q in queries):
        raise Refused(EXHAUSTED)
    if len({key_of(k) for k in docs}) != len(docs):
        raise Refused(INVALID_ARGUMENT)
    tb = request["time_bounds"]
    if tb is not None and tb["not_before_ms"] > tb["not_after_ms"]:
        raise Refused(INVALID_ARGUMENT)
    bounds = []
    for q in queries:
        agg = query.is_aggregate(q)
        bounds.append({
            "collection": q["collection"],
            "row_limit": 0 if agg else query.page_size(q),
            "group_limit": (q["limit"] if q["limit"] is not None else limits.max_rows) if agg else None,
            "by_budget": agg and q["limit"] is None,
        })
    return [key_of(k) for k in docs], bounds, tb


def validate_read(data, points, bounds, lease, time_bounds, limits, incarnation):
    """semantic.rs:103-204 followed by the build of semantic.rs:256-310."""
    outer = parse_reply(data, t_read_outer)
    now = outer["trusted_leader_time_ms"]
    if time_bounds is None and now is None:
        pass
    elif (time_bounds is not None and now is not None
          and time_bounds["not_before_ms"] <= time_bounds["not_after_ms"]
          and time_bounds["not_before_ms"] <= now <= time_bounds["not_after_ms"]):
        pass
    else:
        raise Refused(DATA_LOSS)
    if not expected_incarnation(outer["incarnation"], incarnation):
        raise Refused(DATA_LOSS)
    revision = outer["revision"]
    if lease is not None and (revision != lease["revision"]
                              or outer["incarnation"] != lease["incarnation"]
                              or outer["policy_epoch"] != lease["policy_epoch"]
                              or outer["schema_epoch"] != lease["schema_epoch"]):
        raise Refused(DATA_LOSS)
    documents = array(outer["documents"], len(points))
    if len(documents) != len(points):
        raise Refused(DATA_LOSS)
    bodies = []
    for node, expected in zip(documents, points):
        point = typed(node, t_point)
        if key_of(point["key"]) != expected:
            raise Refused(DATA_LOSS)
        if point["document"] is not None:
            document = typed(point["document"], t_document)
            if document["id"] != expected[1] or document["version"] == 0 or document["version"] > revision:
                raise Refused(DATA_LOSS)
            bodies.append(document["body"])
    results = array(outer["queries"], len(bounds))
    if len(results) != len(bounds):
        raise Refused(DATA_LOSS)
    epochs = typed(outer["collection_epochs"], t_epochs)
    if any(v > revision for v in epochs.values()) or set(epochs) != {b["collection"] for b in bounds}:
        raise Refused(DATA_LOSS)
    for node, bound in zip(results, bounds):
        result = typed(node, t_query_result)
        if result["revision"] != revision or result["cursor"] is not None:
            raise Refused(DATA_LOSS)
        data_epoch = epochs[bound["collection"]]
        rows = array(result["rows"], bound["row_limit"])
        group_limit = bound["group_limit"]
        aggregates = array(result["aggregates"],
                           group_limit if group_limit is not None else limits.max_rows,
                           EXHAUSTED if bound["by_budget"] else None)
        if group_limit is None and aggregates:
            raise Refused(DATA_LOSS)
        ids = set()
        for row_node in rows:
            row = typed(row_node, t_row)
            if (row["id"] == "" or row["version"] == 0 or row["version"] > revision
                    or row["version"] > data_epoch or row["id"] in ids):
                raise Refused(DATA_LOSS)
            ids.add(row["id"])
            bodies.append(row["body"])
        bodies.extend(aggregates)
    # Expected::decode: every body and aggregate is built literally.
    for node in bodies:
        literal(data, node, limits)
    return revision


def validate_scan(data, lease, collection, after, limit, limits, incarnation):
    """semantic.rs:205-239 followed by the build of semantic.rs:311-325."""
    outer = parse_reply(data, t_scan_outer)
    snap = outer["snapshot"]
    if (any(snap[k] != lease[k] for k in ("lease_id", "revision", "incarnation",
                                          "policy_epoch", "schema_epoch", "ttl_ms"))
            or not expected_incarnation(snap["incarnation"], incarnation)
            or outer["data_epoch"] > lease["revision"]
            or outer["collection"] != collection):
        raise Refused(DATA_LOSS)
    rows = array(outer["documents"], limit)
    previous = after if after is not None else ""
    bodies = []
    for node in rows:
        document = typed(node, t_document)
        if (document["version"] == 0 or document["version"] > outer["data_epoch"]
                or utf8(document["id"]) <= utf8(previous)):
            raise Refused(DATA_LOSS)
        previous = document["id"]
        bodies.append(document["body"])
    nxt = outer["next_after_id"]
    if nxt is not None and (not rows or nxt != previous):
        raise Refused(DATA_LOSS)
    for node in bodies:
        literal(data, node, limits)
    return len(rows)


def reply(response, limits):
    json_envelope(response, limits)
    tokens.admit_raw(response, limits)


# ---------------------------------------------------------------------------
# Entry points (all return a tuple whose first item is the outcome)
# ---------------------------------------------------------------------------

def _run(fn, width):
    try:
        return fn()
    except Refused as refused:
        return (refused.outcome,) + (None,) * (width - 1)


def read_request(request_json, limits):
    """(outcome,): prepare_read (mod.rs:108-119) under JsonRead-style admission.

    There is no expected incarnation here, so its nil check is not run.
    """
    def go():
        request = query.parse_request(request_json, t_read_request)
        check_limits(limits)
        query.encode(read_request_tree(request), limits)
        expected_read(request, limits)
        return (OK,)
    return _run(go, 1)


def read_response(request_json, response_json, limits, expected_incarnation_text):
    """(outcome, revision): read_snapshot (mod.rs:209-218)."""
    def go():
        request = query.parse_request(request_json, t_read_request)
        incarnation = caller_incarnation(expected_incarnation_text)
        check_limits(limits)
        query.encode(read_request_tree(request), limits)
        points, bounds, time_bounds = expected_read(request, limits)
        reply(response_json, limits)
        revision = validate_read(bytes(response_json), points, bounds, None, time_bounds,
                                 limits, incarnation)
        return (OK, revision)
    return _run(go, 2)


def open_response(ttl_ms, response_json, limits, expected_incarnation_text):
    """(outcome, revision): open_snapshot_lease (mod.rs:91-107, 199-208)."""
    def go():
        ttl = int_arg(ttl_ms)
        incarnation = caller_incarnation(expected_incarnation_text)
        check_limits(limits)
        query.encode(open_tree(ttl), limits)
        if ttl == 0:
            raise Refused(INVALID_ARGUMENT)
        reply(response_json, limits)
        lease = parse_reply(bytes(response_json), t_lease)
        if (lease["ttl_ms"] == 0 or lease["ttl_ms"] != ttl
                or not sjson.canonical_non_nil(lease["lease_id"])
                or not expected_incarnation(lease["incarnation"], incarnation)):
            raise Refused(DATA_LOSS)
        return (OK, lease["revision"])
    return _run(go, 2)


def parse_lease(lease_json):
    """The admitted lease the caller holds. Only its type is checked here."""
    return query.parse_request(lease_json, t_lease)


def points_response(lease_json, documents_json, response_json, limits, expected_incarnation_text):
    """(outcome, revision): read_snapshot_page (mod.rs:120-159, 219-238)."""
    def go():
        lease = parse_lease(lease_json)
        documents = query.parse_request(documents_json, t_seq(t_document_key))
        incarnation = caller_incarnation(expected_incarnation_text)
        check_limits(limits)
        if len(documents) > limits.max_rows:
            raise Refused(EXHAUSTED)
        query.encode(points_tree(lease["lease_id"], documents), limits)
        if len({key_of(k) for k in documents}) != len(documents):
            raise Refused(INVALID_ARGUMENT)
        reply(response_json, limits)
        revision = validate_read(bytes(response_json), [key_of(k) for k in documents], [], lease,
                                 None, limits, incarnation)
        return (OK, revision)
    return _run(go, 2)


def scan_response(lease_json, collection, after, limit, response_json, limits,
                  expected_incarnation_text):
    """(outcome, row_count): scan_snapshot_page (mod.rs:160-197, 239-262)."""
    def go():
        lease = parse_lease(lease_json)
        name = text_arg(collection)
        after_id = None if after is None else text_arg(after)
        count = int_arg(limit)
        incarnation = caller_incarnation(expected_incarnation_text)
        check_limits(limits)
        if count == 0 or count > limits.max_rows:
            raise Refused(EXHAUSTED)
        query.encode(scan_tree(lease["lease_id"], name, after_id, count), limits)
        reply(response_json, limits)
        rows = validate_scan(bytes(response_json), lease, name, after_id, count, limits, incarnation)
        return (OK, rows)
    return _run(go, 2)
