"""Rebuild vectors/*.json from the concrete inputs of the Rust tests.

    /opt/homebrew/bin/python3.12 make_vectors.py

Each vector: {"id", "source", "test", "line", "func", "args", "expect",
"asserted", "note"}. `asserted` says what the Rust test itself asserts:
"exact" (the outcome or value checked), "ok" (unwrap), or "error" (is_err; the
specific outcome in `expect` is the one the Rust code path produces, derived by
reading it). Vectors with source "derived" have no Rust test; they pin the
reference's reading of the code named in `note`.

Argument encoding: {"hex": ...} bytes, {"text": ...} UTF-8 bytes, {"int": n},
{"none": true}, {"limits": [nine ints]}. Expected values: ints, null, or
{"hex": ...}.

Values that are random in the Rust tests (Uuid::new_v4, tempdir paths) are
fixed stand-ins here; the outcomes do not depend on which values they are.
"""

import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from query import pb_bytes, pb_query_response, pb_row, pb_varint  # noqa: E402

SNAP = "crates/kasumi-client/src/snapshot_decode/tests.rs"
TOK = "crates/kasumi-client/src/snapshot_decode/tokens.rs"
REQ = "crates/kasumi-client/src/snapshot_decode/request.rs"
LIT = "crates/kasumi-client/src/literal_decode/tests.rs"
STAGED = "crates/kasumi-client/src/staged_status.rs"
PROFILE = "crates/kasumi-client/src/profile.rs"
KEYS = "crates/kasumi-types/src/canonical_keys.rs"

U64_MAX = (1 << 64) - 1
INC = "8a5f8c6e-3b0d-4c1e-9f2a-6d7e8b9c0a1b"          # stand-in for Uuid::new_v4()
OTHER_INC = "1b2c3d4e-5f60-4718-8a9b-0c1d2e3f4a5b"    # second Uuid::new_v4()
LEASE_ID = "0d1e2f30-4152-4637-8899-aabbccddeeff"     # lease Uuid::new_v4()
NIL = "00000000-0000-0000-0000-000000000000"


class Raw:
    """A JSON number lexeme emitted verbatim."""

    def __init__(self, text):
        self.text = text


def ser(value, sort):
    """serde_json compact output; sort=True for serde_json::Value maps."""
    if isinstance(value, Raw):
        return value.text
    if value is None:
        return "null"
    if value is True:
        return "true"
    if value is False:
        return "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)
    if isinstance(value, list):
        return "[" + ",".join(ser(x, sort) for x in value) + "]"
    if isinstance(value, dict):
        keys = sorted(value, key=lambda k: k.encode("utf-8")) if sort else list(value)
        return "{" + ",".join(json.dumps(k, ensure_ascii=False) + ":" + ser(value[k], sort)
                              for k in keys) + "}"
    raise TypeError(value)


def V(value):
    """serde_json::to_vec of a serde_json::Value (keys sorted)."""
    return ser(value, True).encode("utf-8")


def S(value):
    """serde_json::to_vec of a typed struct (field order as written)."""
    return ser(value, False).encode("utf-8")


def text(t):
    return {"text": t}


def hexa(b):
    return {"hex": bytes(b).hex()}


def jsonarg(b):
    """Bytes that are UTF-8 are stored as text for readability."""
    try:
        return {"text": bytes(b).decode("utf-8")}
    except UnicodeDecodeError:
        return hexa(b)


def lim(*values):
    return {"limits": list(values)}


def none():
    return {"none": True}


def num(n):
    return {"int": n}


VECTORS = {}


def add(group, source, test, line, func, args, expect, asserted, note=""):
    entries = VECTORS.setdefault(group, [])
    entries.append({
        "id": "%s-%03d" % (group, len(entries) + 1),
        "source": source, "test": test, "line": line, "func": func,
        "args": args, "expect": expect, "asserted": asserted, "note": note,
    })


# ---------------------------------------------------------------------------
# tokens.rs tests
# ---------------------------------------------------------------------------

T_LIMITS = (1024, 65536, 65536, 4, 32, 8, 8, 4, 1 << 20)
T = "scans_ignored_duplicate_and_shallow_tokens_before_serde"
for line, data in [
    (409, r'{"x": [[[[[]]]]]}'),
    (410, "[" + ",".join(["0"] * 33) + "]"),
    (411, r'{"x": 123456789, "x": 1}'),
    (412, '"' + r"\u0061" * 9 + '"'),
]:
    add("tokens", TOK, T, line, "tokens_admit", [text(data), lim(*T_LIMITS)],
        ["resource_exhausted"], "error")
add("tokens", TOK, T, 416, "tokens_admit", [text(r'{"x":"\ud83d\ude00","x":-1.25e2}'),
                                             lim(*T_LIMITS)], ["ok"], "ok")
for data in ["01", "1e", "[1,]", '{"x":}', r'"\ud800"']:
    add("tokens", TOK, T, 417, "tokens_admit", [text(data), lim(*T_LIMITS)], ["data_loss"], "error")

# ---------------------------------------------------------------------------
# snapshot_decode/tests.rs
# ---------------------------------------------------------------------------

SL = (64 << 10, 64 << 10, 64 << 10, 64, 262144, 1 << 20, 4096, 1000, 2 << 20)


def base_reply(**changes):
    reply = {"revision": 4, "incarnation": INC, "policy_epoch": 1, "schema_epoch": 1,
             "trusted_leader_time_ms": None, "collection_epochs": {}, "documents": [],
             "queries": []}
    reply.update(changes)
    return reply


def read_req(documents, queries, bounds):
    return {"documents": [{"collection": c, "id": i} for c, i in documents],
            "queries": queries, "time_bounds": bounds}


T = "bounded_snapshot_requires_exact_trusted_leader_time_witness"
req = read_req([("docs", "lease")], [], {"not_before_ms": 100, "not_after_ms": 200})
add("snapshot", SNAP, T, 40, "read_request", [jsonarg(S(req)), lim(*SL)], ["ok"], "ok")
points = [{"key": {"collection": "docs", "id": "lease"}, "document": None}]
for now in (100, 200):
    add("snapshot", SNAP, T, 43, "read_response",
        [jsonarg(S(req)), jsonarg(V(base_reply(documents=points, trusted_leader_time_ms=now))),
         lim(*SL), text(INC)], ["ok", 4], "ok")
for now in (None, 99, 201):
    add("snapshot", SNAP, T, 49, "read_response",
        [jsonarg(S(req)), jsonarg(V(base_reply(documents=points, trusted_leader_time_ms=now))),
         lim(*SL), text(INC)], ["data_loss", None], "error")
removed = base_reply(documents=points)
del removed["trusted_leader_time_ms"]
add("snapshot", SNAP, T, 57, "read_response",
    [jsonarg(S(req)), jsonarg(V(removed)), lim(*SL), text(INC)], ["data_loss", None], "error")
inverted = read_req([("docs", "lease")], [], {"not_before_ms": 201, "not_after_ms": 200})
add("snapshot", SNAP, T, 71, "read_request", [jsonarg(S(inverted)), lim(*SL)],
    ["invalid_argument"], "error", "Expected::read refuses inverted bounds before sending")
add("snapshot", SNAP, T, 71, "read_response",
    [jsonarg(S(inverted)), jsonarg(V(base_reply(documents=points, trusted_leader_time_ms=200))),
     lim(*SL), text(INC)], ["invalid_argument", None], "error")

T = "exact_points_scope_order_and_revision_are_checked_before_values"
req = read_req([("docs", "a")], [], None)
point = {"key": {"collection": "docs", "id": "a"},
         "document": {"id": "a", "version": 4, "body": {"data": [1, 2]}}}
valid = base_reply(documents=[point])
add("snapshot", SNAP, T, 106, "tokens_admit", [jsonarg(V(valid)), lim(*SL)], ["ok"], "ok")
add("snapshot", SNAP, T, 107, "read_response",
    [jsonarg(S(req)), jsonarg(V(valid)), lim(*SL), text(INC)], ["ok", 4], "ok")
changed = []
p = json.loads(json.dumps(point)); p["key"]["id"] = "foreign"
changed.append(base_reply(documents=[p]))
p = json.loads(json.dumps(point)); p["document"]["version"] = 5
changed.append(base_reply(documents=[p]))
changed.append(base_reply(documents=[point], incarnation=OTHER_INC))
changed.append(base_reply(documents=[point, point]))
changed.append(base_reply(documents=[point], queries=[{}]))
for index, candidate in enumerate(changed):
    add("snapshot", SNAP, T, 111 + index, "read_response",
        [jsonarg(S(req)), jsonarg(V(candidate)), lim(*SL), text(INC)], ["data_loss", None], "error",
        "change %d" % index)
lease = {"lease_id": LEASE_ID, "revision": 4, "incarnation": INC, "policy_epoch": 1,
         "schema_epoch": 1, "ttl_ms": 1000}


def page(doc_id="b", data_epoch=4):
    return {"snapshot": lease, "collection": "docs", "data_epoch": data_epoch,
            "documents": [{"id": doc_id, "version": 4, "body": {}}], "next_after_id": "b"}


for line, pg, expect, asserted in [
    (141, page(), ["ok", 1], "ok"),
    (143, page(doc_id="a"), ["data_loss", None], "error"),
    (149, page(data_epoch=3), ["data_loss", None], "error"),
    (154, page(data_epoch=5), ["data_loss", None], "error"),
]:
    add("snapshot", SNAP, T, line, "scan_response",
        [jsonarg(S(lease)), text("docs"), text("a"), num(2), jsonarg(V(pg)), lim(*SL), text(INC)],
        expect, asserted)

T = "literal_marker_keys_and_nested_payloads_round_trip_as_ordinary_documents"
raw = (br'{"$serde_json::private::RawValue":"[null,null]","\u0024serde_json::private::Number":'
       br'"123456789012345678901234567890","ordinary":{"values":[1,true,null,"text"]}}')
add("snapshot", SNAP, T, 241, "tokens_admit", [jsonarg(raw), lim(*SL)], ["ok"], "ok")
add("snapshot", SNAP, T, 242, "tokens_literal", [jsonarg(raw), lim(*SL)], ["ok"], "ok")
literal_value = {"$serde_json::private::RawValue": "[null,null]",
                 "$serde_json::private::Number": "123456789012345678901234567890",
                 "ordinary": {"values": [1, True, None, "text"]}}
add("snapshot", SNAP, T, 253, "tokens_literal", [jsonarg(V(literal_value)), lim(*SL)], ["ok"], "ok")
outer = base_reply(documents=[{"key": {"collection": "docs", "id": "a"},
                               "document": {"id": "a", "version": 4, "body": literal_value}}])
add("snapshot", SNAP, T, 267, "tokens_admit", [jsonarg(V(outer)), lim(*SL)], ["ok"], "ok")
add("snapshot", SNAP, T, 268, "read_response",
    [jsonarg(S(req)), jsonarg(V(outer)), lim(*SL), text(INC)], ["ok", 4], "ok")

T = "outbound_borrowed_walk_and_nil_scope_fail_before_encoding_growth"
deep = "leaf"
for _ in range(8):
    deep = [deep]
add("snapshot", SNAP, T, 284, "encode_value",
    [jsonarg(V(deep)), lim(64 << 10, 64 << 10, 64 << 10, 3, 262144, 1 << 20, 4096, 1000, 2 << 20)],
    ["resource_exhausted"], "error")
empty = read_req([], [], None)
add("snapshot", SNAP, T, 287, "read_response",
    [jsonarg(S(empty)), jsonarg(V(base_reply())), lim(*SL), text(NIL)],
    ["invalid_argument", None], "error", "SnapshotReadOptions::admit refuses a nil incarnation")

T = "parser_error_payload_drops_before_worker_admission_is_released"
reply = base_reply()
reply["x" * (16 << 10)] = 0
add("snapshot", SNAP, T, 318, "read_response",
    [jsonarg(S(empty)), jsonarg(V(reply)), lim(*SL), text(INC)], ["data_loss", None], "exact")

GL = (64 << 10, 64 << 10, 64 << 10, 64, 262144, 1 << 20, 4096, 2, 2 << 20)


def group_query(collection, limit):
    q = {"collection": collection, "sort": ["-/values/n"], "group_by": ["/region"],
         "aggregate": {"n": {"count": "*"}}}
    if limit is not None:
        q["limit"] = limit
    return q


T = "snapshot_groups_follow_the_query_limit_and_the_client_budget"
groups2 = [{"group": {"region": "eu"}, "values": {"n": 3}},
           {"group": {"region": "jp"}, "values": {"n": 1}}]
reply = base_reply(collection_epochs={"docs": 4},
                   queries=[{"revision": 4, "rows": [], "cursor": None, "aggregates": groups2}])
for limit, expect, asserted in [(None, ["ok", 4], "ok"), (1, ["data_loss", None], "error"),
                                (2, ["ok", 4], "ok"), (3, ["resource_exhausted", None], "error")]:
    add("snapshot", SNAP, T, 387, "read_response",
        [jsonarg(S(read_req([], [group_query("docs", limit)], None))), jsonarg(V(reply)), lim(*GL),
         text(INC)], expect, asserted, "limit %r" % (limit,))

T = "snapshot_groups_beyond_the_client_budget_are_its_refusal_not_corruption"
groups3 = [{"group": {"region": "eu"}, "values": {"n": 3}},
           {"group": {"region": "jp"}, "values": {"n": 2}},
           {"group": {"region": "us"}, "values": {"n": 1}}]
reply = base_reply(collection_epochs={"docs": 4},
                   queries=[{"revision": 4, "rows": [], "cursor": None, "aggregates": groups3}])
for limit, expect in [(None, ["resource_exhausted", None]), (2, ["data_loss", None])]:
    add("snapshot", SNAP, T, 427, "read_response",
        [jsonarg(S(read_req([], [group_query("docs", limit)], None))), jsonarg(V(reply)), lim(*GL),
         text(INC)], expect, "exact", "limit %r" % (limit,))

T = "query_rows_cannot_advance_beyond_their_collection_epoch"
req = read_req([], [{"collection": "docs", "limit": 2, "allow_scan": True}], None)
for version, expect, asserted, line in [(9, ["data_loss", None], "error", 453),
                                        (2, ["ok", 10], "ok", 458)]:
    reply = base_reply(revision=10, collection_epochs={"docs": 2}, queries=[{
        "revision": 10, "rows": [{"id": "a", "version": version,
                                  "body": {"value": "too new for this collection"}, "score": None}],
        "aggregates": [], "cursor": None}])
    add("snapshot", SNAP, T, line - 1, "tokens_admit", [jsonarg(V(reply)), lim(*SL)], ["ok"], "ok")
    add("snapshot", SNAP, T, line, "read_response",
        [jsonarg(S(req)), jsonarg(V(reply)), lim(*SL), text(INC)], expect, asserted)

T = "shared_document_bridge_retains_real_decode_owner_and_drains_after_last_clone"
raw = (br'{"amount":90071992547409931234567890.123456789,"nested":{"items":[true,null,"value"]},'
       br'"$serde_json::private::Number":"literal key"}')
add("snapshot", SNAP, T, 472, "tokens_admit", [jsonarg(raw), lim(*SL)], ["ok"], "ok")
add("snapshot", SNAP, T, 477, "tokens_literal", [jsonarg(raw), lim(*SL)], ["ok"], "ok")

# Derived: no Rust test exercises these entry points with bytes.
open_lease = {"lease_id": LEASE_ID, "revision": 7, "incarnation": INC, "policy_epoch": 1,
              "schema_epoch": 2, "ttl_ms": 1000}
add("snapshot", "derived", "open_snapshot_lease", 0, "open_response",
    [num(1000), jsonarg(S(open_lease)), lim(*SL), text(INC)], ["ok", 7], "derived",
    "semantic.rs:93-102")
add("snapshot", "derived", "open_snapshot_lease", 0, "open_response",
    [num(999), jsonarg(S(open_lease)), lim(*SL), text(INC)], ["data_loss", None], "derived",
    "semantic.rs:96 ttl differs from the request")
add("snapshot", "derived", "open_snapshot_lease", 0, "open_response",
    [num(0), jsonarg(S(open_lease)), lim(*SL), text(INC)], ["invalid_argument", None], "derived",
    "mod.rs:91-107 prepare_open refuses ttl 0 after encoding")
upper = dict(open_lease, lease_id=LEASE_ID.upper())
add("snapshot", "derived", "open_snapshot_lease", 0, "open_response",
    [num(1000), jsonarg(S(upper)), lim(*SL), text(INC)], ["data_loss", None], "derived",
    "semantic.rs:338-340 the lease id must be canonical lowercase")
add("snapshot", "derived", "read_snapshot_page", 0, "points_response",
    [jsonarg(S(lease)), jsonarg(S([{"collection": "docs", "id": "a"}])),
     jsonarg(V(base_reply(documents=[point]))), lim(*SL), text(INC)], ["ok", 4], "derived",
    "mod.rs:120-159, semantic.rs:103-204 with a lease")
add("snapshot", "derived", "read_snapshot_page", 0, "points_response",
    [jsonarg(S(lease)), jsonarg(S([{"collection": "docs", "id": "a"}])),
     jsonarg(V(base_reply(documents=[point], schema_epoch=2))), lim(*SL), text(INC)],
    ["data_loss", None], "derived", "semantic.rs:118-124 epochs must equal the lease")
add("snapshot", "derived", "read_snapshot_page", 0, "points_response",
    [jsonarg(S(lease)), jsonarg(S([{"collection": "docs", "id": "a"}, {"collection": "docs", "id": "a"}])),
     jsonarg(V(base_reply(documents=[point, point]))), lim(*SL), text(INC)],
    ["invalid_argument", None], "derived", "mod.rs:120-159 duplicate points refused before sending")

# ---------------------------------------------------------------------------
# request.rs tests (encode of a serde_json::Value)
# ---------------------------------------------------------------------------


def rl(decoded):
    return lim(1 << 20, 1024, 1024, 64, U64_MAX, 1 << 20, 4096, 1000, decoded)


def object32(nested, leaf):
    return {"%04d" % i: (object32(False, leaf) if i == 0 and nested else leaf) for i in range(32)}


T = "canonical_wrapper_admission_bounds_actual_sorting_workspace"
value = object32(True, True)
add("request", REQ, T, 423, "encode_value", [jsonarg(V(value)), rl(2200)], ["resource_exhausted"], "error")
add("request", REQ, T, 429, "encode_value", [jsonarg(V(value)), rl(100000)], ["ok"], "ok")
T = "map_workspace_admission_precedes_sorting_body"
# Probe leaves are serialize_u64(1): request.rs number() checks the lexeme
# length and charges one node with no bytes, exactly what a JSON `true` costs.
# A JSON number would instead be a serde_json::Value number, which walks as the
# arbitrary-precision struct (two nodes, a depth level and its lexeme bytes).
PROBE_NOTE = "probe re-expressed as a Value with true leaves: a u64 leaf walks like a bool"
wide = {"%04d" % i: True for i in range(1024)}
add("request", REQ, T, 442, "encode_value", [jsonarg(V(wide)), rl(4096)], ["resource_exhausted"],
    "error", PROBE_NOTE)
T = "map_workspace_sums_live_parents_and_releases_on_success_and_error"
nested = object32(True, True)
add("request", REQ, T, 468, "encode_value", [jsonarg(V(nested)), rl(2200)], ["resource_exhausted"],
    "error", PROBE_NOTE)
add("request", REQ, T, 479, "encode_value", [jsonarg(V(nested)), rl(100000)], ["ok"], "ok", PROBE_NOTE)
numbers = object32(True, 1)
add("request", "derived", "value_numbers", 0, "encode_value", [jsonarg(V(numbers)), rl(100000)],
    ["resource_exhausted"], "derived",
    "request.rs:20-321: with Value number leaves the same shape costs 192 nodes and 319 bytes "
    "(100856 > 100000), unlike the u64 probe")

# ---------------------------------------------------------------------------
# literal_decode/tests.rs
# ---------------------------------------------------------------------------

QL = [64 << 10, 512 << 10, 512 << 10, 32, 5000, 64 << 10, 1024, 100, 16 << 20]


def ql(**changes):
    values = list(QL)
    names = ["req", "wire", "json", "depth", "nodes", "string", "number", "rows", "decoded"]
    for name, value in changes.items():
        values[names.index(name)] = value
    return lim(*values)


body = {"number": {"$serde_json::private::Number": "7"},
        "raw": {"$serde_json::private::RawValue": "not JSON"},
        "deep_text": {"$serde_json::private::RawValue": "[" * 256 + "0" + "]" * 256},
        "integer": Raw("340282366920938463463374607431768211456"),
        "decimal": Raw("90071992547409931234567890.123456789"),
        "exponent": Raw("1e+400")}   # "1e400".parse::<Number>() keeps the scanner's "1e+400"
BODY = V(body)


def query_wire(body_bytes, count):
    rows = [pb_row("id-%d" % i, 4, body_bytes) for i in range(count)]
    return pb_query_response(4, rows=rows, cursor="opaque-original")


def aggregate_wire(body_bytes):
    return pb_query_response(4, aggregates=[body_bytes])


REQUEST = {"collection": "docs", "limit": 10, "allow_scan": True}
PAGED = dict(REQUEST, cursor="opaque-original")
TOTALS = {"collection": "docs", "aggregate": {"n": {"count": "*"}}}
TOTALS_PAGED = dict(TOTALS, cursor="opaque-original")
PAGE_NOTE = ("wire::query with an expected revision is the continuation path: the request "
             "carries the page cursor and the expected revision is page_revision")

T = "ordinary_query_preserves_literal_keys_numbers_and_original_page_revision"
wire2 = query_wire(BODY, 2)
add("query", LIT, T, 79, "query_response", [jsonarg(S(PAGED)), num(4), hexa(wire2), ql()],
    ["ok", 4, 2], "ok", PAGE_NOTE)
add("query", LIT, T, 82, "query_response", [jsonarg(S(PAGED)), num(3), hexa(wire2), ql()],
    ["data_loss", None, None], "error", PAGE_NOTE)
add("query", LIT, T, 85, "query_response",
    [jsonarg(S(TOTALS_PAGED)), num(4), hexa(aggregate_wire(BODY)), ql()], ["ok", 4, 0], "ok", PAGE_NOTE)
add("query", LIT, T, 87, "query_response", [jsonarg(S(TOTALS_PAGED)), num(4), hexa(wire2), ql()],
    ["data_loss", None, None], "error", PAGE_NOTE)
add("query", LIT, T, 88, "query_response",
    [jsonarg(S(PAGED)), num(4), hexa(aggregate_wire(BODY)), ql()], ["data_loss", None, None], "error",
    PAGE_NOTE)
add("query", LIT, T, 89, "query_response", [jsonarg(S(PAGED)), num(4), hexa(wire2), ql()],
    ["ok", 4, 2], "exact", "prepare_query_page(request, \"opaque-original\", 4) then decode")
add("query", LIT, T, 95, "query_response",
    [jsonarg(S(dict(REQUEST, cursor="oversized-original-cursor"))), num(4), hexa(wire2), ql(string=3)],
    ["resource_exhausted", None, None], "error")

T = "grouped_query_admits_only_the_requested_number_of_results"
groups = pb_query_response(4, aggregates=[
    V({"group": {"region": "eu"}, "values": {"n": 3}}),
    V({"group": {"region": "jp"}, "values": {"n": 1}})])
for limit, prepare in [(None, "ok"), (1, "ok"), (2, "ok"), (3, "resource_exhausted"), (0, "ok")]:
    q = group_query("invoices", limit)
    add("query", LIT, T, 133, "query_request", [jsonarg(S(q)), ql(rows=2)], [prepare],
        "ok" if prepare == "ok" else "error", "limit %r" % (limit,))
    if limit in (None, 1, 2):
        expect = ["ok", 4, 0] if limit != 1 else ["resource_exhausted", None, None]
        add("query", LIT, T, 139, "query_response", [jsonarg(S(q)), none(), hexa(groups), ql(rows=2)],
            expect, "ok" if limit != 1 else "error", "limit %r" % (limit,))

T = "query_budget_is_aggregate_across_rows_and_ignored_wire_is_rejected"
small = V({"x": "data"})
wire_small = query_wire(small, 2)
for line, limits in [(152, ql(nodes=20)), (156, ql(decoded=9000)), (159, ql(json=len(small) * 2 - 1))]:
    add("query", LIT, T, line, "query_response", [jsonarg(S(REQUEST)), none(), hexa(wire_small), limits],
        ["resource_exhausted", None, None], "error")
extra = query_wire(small, 1) + bytes([40, 0])
add("query", LIT, T, 162, "query_response", [jsonarg(S(REQUEST)), none(), hexa(extra), ql()],
    ["data_loss", None, None], "error")

T = "numeric_lexeme_and_request_clone_work_are_admitted_before_construction"
large = {"collection": "docs", "filter": {"/x": Raw("340282366920938463463374607431768211456")},
         "limit": 10, "allow_scan": True}
add("query", LIT, T, 181, "query_request", [jsonarg(S(large)), ql(number=8)], ["resource_exhausted"], "error")
add("query", LIT, T, 182, "query_response",
    [jsonarg(S(REQUEST)), none(), hexa(query_wire(BODY, 1)), ql(number=8)],
    ["resource_exhausted", None, None], "error")
add("query", LIT, T, 188, "query_request", [jsonarg(S(REQUEST)), ql(decoded=512)],
    ["resource_exhausted"], "error")

T = "numeric_request_lexemes_do_not_consume_literal_string_key_limits"
for line, data, expect in [
    (197, b"123", "ok"), (199, b"1234", "resource_exhausted"), (200, b'"123"', "resource_exhausted"),
    (201, b'{"$serde_json::private::Number":"1"}', "resource_exhausted"),
    (203, b'{"$serde_json::private::RawValue":"1"}', "resource_exhausted"),
]:
    add("query", LIT, T, line, "encode_value", [jsonarg(data), ql(string=1, number=3)], [expect],
        "ok" if expect == "ok" else "error")
for line, data in [(211, b'{"$serde_json::private::Number":"1234"}'),
                   (216, b'{"$serde_json::private::RawValue":"1234"}')]:
    add("query", LIT, T, line, "encode_value", [jsonarg(data), ql(string=64, number=1)], ["ok"], "ok")

T = "literal_query_decoder_accepts_exactly_what_typed_decoding_accepts"
accepted = [
    r'{"collection":"docs"}',
    r'{"collection":"docs","filter":{},"sort":[],"select":[],"allow_scan":false}',
    r'{"collection":"docs","filter":{"/status":"open","/amount":{"gte":10.25,"lt":1e400}},"sort":["-/amount","/id"],"select":["/amount","/customer/name"],"limit":20}',
    r'{"collection":"docs","filter":{"or":[{"/a":null},{"/b":{"in":[1,"x",true]}}],"not":{"/tags":{"contains":"t"}},"and":[{"/c":{"exists":false}}]}}',
    r'{"collection":"docs","filter":{"/x":{"eq":{"$serde_json::private::Number":"7"}}}}',
    '{"collection":"docs","search":{"index":"body","query":"\u6771\u4eac"},"group_by":["/s"],"aggregate":{"n":{"count":"*"},"m":{"avg":"/v","scale":2}}}',
    r'{"collection":"docs","group_by":["/s"],"aggregate":{"n":{"count":"*"}},"sort":["-/values/n","/group/s"],"limit":5}',
    r'{"collection":"docs","limit":null,"cursor":null}',
    r'{"collection":"docs","filter":{"/s":"x"},"sort":["-/at"],"paging":"seek","cursor":"7b7d"}',
    r'{"collection":"docs","paging":"snapshot"}',
]
rejected = [
    r'{"collection":"docs","filter":{"status":"open"}}',
    r'{"collection":"docs","filter":{"/a":1,"/a":2}}',
    r'{"collection":"docs","filter":{"/a":{"gtt":1}}}',
    r'{"collection":"docs","filter":{"/a":[1]}}',
    r'{"collection":"docs","filter":{"/a":{}}}',
    r'{"collection":"docs","filter":{"or":[]}}',
    r'{"collection":"docs","aggregate":{"n":{"count":"*"},"n":{"count":"*"}}}',
    r'{"collection":"docs","projection":["/a"]}',
    r'{"collection":"docs","sort":["amount"]}',
    r'{"collection":"docs","paging":"keyset"}',
]
for index, data in enumerate(accepted):
    add("query", LIT, T, 802 + index, "query_request", [text(data), ql()], ["ok"], "ok",
        "serde_json::from_str::<QueryRequest> accepts it")
for index, data in enumerate(rejected):
    add("query", LIT, T, 819 + index, "query_request", [text(data), ql()], ["invalid_argument"],
        "error", "serde_json::from_str::<QueryRequest> refuses it")

# ---------------------------------------------------------------------------
# Collections (derived: no Rust test decodes a CollectionsResponse)
# ---------------------------------------------------------------------------

definition = S({"name": "docs", "write_mode": "mutable", "retention_class": "operational",
                "schema": {"type": "object"}, "indexes": [], "strict_read_audit": False})
add("collections", "derived", "collections", 0, "collections_response",
    [hexa(pb_bytes(1, definition) * 2), ql()], ["ok", 2], "derived", "wire.rs:132-155, json.rs:136-149")
add("collections", "derived", "collections", 0, "collections_response",
    [hexa(pb_bytes(1, definition) * 3), ql(rows=2)], ["resource_exhausted", None], "derived",
    "wire.rs:143 a third definition exceeds max_rows 2")
missing = S({"name": "docs", "write_mode": "mutable", "retention_class": "operational",
             "schema": {}, "indexes": []})
add("collections", "derived", "collections", 0, "collections_response",
    [hexa(pb_bytes(1, missing)), ql()], ["data_loss", None], "derived",
    "json.rs:146 strict_read_audit is required here although serde would default it")
add("collections", "derived", "collections", 0, "collections_response",
    [hexa(b""), ql()], ["ok", 0], "derived", "an empty CollectionsResponse")
add("collections", "derived", "collections", 0, "collections_response",
    [hexa(pb_varint(1 << 3) + pb_varint(1)), ql()], ["data_loss", None], "derived",
    "wire.rs:151 field 1 as a varint is an unknown field")

# ---------------------------------------------------------------------------
# staged_status.rs
# ---------------------------------------------------------------------------

chunk = S({"read_set": [], "operations": [{"op": "delete", "collection": "rows", "id": "row"}]})


def manifest(extra_bytes=0):
    return {"chunk_digests": [hashlib.sha256(chunk).hexdigest()],
            "encoded_chunk_bytes": len(chunk) + extra_bytes, "operation_count": 1,
            "read_assertion_count": 0, "read_collections": [], "write_collections": ["rows"]}


DIGEST = hashlib.sha256(S(manifest())).hexdigest()


def reference(**scope_changes):
    scope = {"tenant": "tenant", "incarnation": "original", "principal": "owner"}
    scope.update(scope_changes)
    return {"scope": scope, "transaction_id": "transaction", "manifest_digest": DIGEST}


def status(ref, man):
    return {"transaction": ref, "manifest": man, "received_chunks": [], "expires_at_ms": None,
            "outcome": {"state": "aborted", "receipt": {"revision": 10, "versions": {}}}}


EXPECTED_REF = jsonarg(S(reference()))
T = "rejects_foreign_status_scope_and_missing_original_identity"
add("staged", STAGED, T, 61, "staged_decode", [jsonarg(S(status(reference(), manifest()))), EXPECTED_REF],
    ["ok"], "ok")
bad = [
    status(reference(principal="replacement"), manifest()),
    status(reference(tenant="other"), manifest()),
    status(reference(incarnation="new"), manifest()),
    status(dict(reference(), transaction_id="other"), manifest()),
    status(dict(reference(), manifest_digest="9" * 64), manifest()),
    status(reference(), manifest(extra_bytes=1)),
]
for index, candidate in enumerate(bad):
    add("staged", STAGED, T, 65 + index, "staged_decode", [jsonarg(S(candidate)), EXPECTED_REF],
        ["data_loss"], "error", "field %d" % index)
missing_scope = status(reference(), manifest())
missing_scope = json.loads(json.dumps(missing_scope))
del missing_scope["transaction"]["scope"]
add("staged", STAGED, T, 82, "staged_decode", [jsonarg(V(missing_scope)), EXPECTED_REF],
    ["data_loss"], "error", "to_value then to_vec: keys sorted")
add("staged", "derived", "staged", 0, "staged_decode",
    [jsonarg(V(status(reference(), manifest()))), EXPECTED_REF], ["ok"], "derived",
    "the same status with sorted keys: the tag is not the first entry of the outcome map")

# ---------------------------------------------------------------------------
# profile.rs
# ---------------------------------------------------------------------------

DIR = "/tmp/kasumi-profile-fixture"   # stand-in for the tempdir


def fixture(**changes):
    p = {
        "format": 2,
        "family_id": "00000000-0000-0000-0000-000000000001",
        "tenant": "bpng-vault",
        "principal": "vault-service",
        "resource": {"kind": "database", "incarnation": "00000000-0000-0000-0000-000000000002"},
        "native_endpoint": "https://localhost:9444",
        "administrative_members": {"1": {"endpoint": "https://localhost:9445",
                                         "certificate_pins": ["ab" * 32]}},
        "mcp_endpoint": "https://localhost:9443/mcp",
        "identity": {"certificate": DIR + "/client.pem", "private_key": DIR + "/client-key.pem"},
        "server_ca": DIR + "/client.pem",
        "native_certificate_pin": "cd" * 32,
        "bearer_file": DIR + "/client.token",
    }
    p.update(changes)
    return p


def pretty(value):
    """serde_json::to_vec_pretty of the typed profile (two-space indent)."""
    return json.dumps(value, indent=2, ensure_ascii=False).encode("utf-8")


FAMILY = "00000000-0000-0000-0000-000000000001"
INC2 = "00000000-0000-0000-0000-000000000002"
fixture_bytes = pretty(fixture())
T = "exact_private_profile_bytes_bind_identity_and_refresh_the_bearer"
add("profile", PROFILE, T, 332, "profile_load", [hexa(fixture_bytes)],
    ["ok", hexa(hashlib.sha256(fixture_bytes).digest())], "exact")
add("profile", PROFILE, T, 335, "profile_binding",
    [hexa(fixture_bytes), text("bpng-vault"), text(INC2), text("vault-service"), text(FAMILY)], ["ok"], "ok")
add("profile", PROFILE, T, 343, "profile_binding",
    [hexa(fixture_bytes), text("bpng-vault"), text(INC2), text("other"), text(FAMILY)], ["invalid"], "error")
add("profile", PROFILE, T, 353, "profile_binding",
    [hexa(fixture_bytes), text("bpng-vault"), text("00000000-0000-0000-0000-000000000003"),
     text("vault-service"), text(FAMILY)], ["invalid"], "error")
paths = [hexa((DIR + "/client.pem").encode()), hexa((DIR + "/client-key.pem").encode()),
         hexa((DIR + "/client.pem").encode())]
add("profile", PROFILE, T, 366, "profile_connection", [hexa(fixture_bytes), num(0)],
    ["ok", hexa(b"https://localhost:9444"), hexa(bytes([0xCD]) * 32)] + paths, "exact",
    "the test asserts one pin; the next test asserts the endpoint and the pin")
add("profile", PROFILE, T, 373, "profile_connection", [hexa(fixture_bytes), num(1)],
    ["ok", hexa(b"https://localhost:9445"), hexa(bytes([0xAB]) * 32)] + paths, "ok",
    "administrative_connections().len() == 1; connection(true) takes its only member")

T = "profile_loader_rejects_retired_shape_and_unsafe_files"
add("profile", PROFILE, T, 384, "profile_load", [hexa(V(fixture(format=1)))], ["invalid", None], "error")
no_principal = fixture()
del no_principal["principal"]
add("profile", PROFILE, T, 388, "profile_load", [hexa(V(no_principal))], ["invalid", None], "error")
compact = S(fixture())
add("profile", PROFILE, T, 389, "profile_load", [hexa(compact)],
    ["ok", hexa(hashlib.sha256(compact).digest())], "derived",
    "the test then fails this file only by its mode and a symlink, which are not bytes")

T = "database_profile_rejects_untrusted_endpoints_purpose_and_secret_files"
binding = [text("bpng-vault"), text(INC2), text("vault-service"), text(FAMILY)]
add("profile", PROFILE, T, 408, "profile_connection", [hexa(fixture_bytes), num(0)],
    ["ok", hexa(b"https://localhost:9444"), hexa(bytes([0xCD]) * 32)] + paths, "exact")
add("profile", PROFILE, T, 417, "profile_binding",
    [hexa(pretty(fixture(native_endpoint="http://localhost:9444")))] + binding, ["invalid"], "error")
add("profile", PROFILE, T, 423, "profile_connection",
    [hexa(pretty(fixture(native_endpoint="https://localhost:9444/other"))), num(0)],
    ["invalid", None, None, None, None, None], "error")
add("profile", PROFILE, T, 426, "profile_connection",
    [hexa(pretty(fixture(native_certificate_pin="invalid"))), num(0)],
    ["invalid", None, None, None, None, None], "error")
add("profile", PROFILE, T, 432, "profile_binding",
    [hexa(pretty(fixture(resource={"kind": "control", "incarnation": INC2})))] + binding,
    ["invalid"], "error")
add("profile", PROFILE, T, 440, "profile_binding",
    [hexa(pretty(fixture(resource={"kind": "database", "incarnation": NIL}))), text("bpng-vault"),
     text(NIL), text("vault-service"), text(FAMILY)], ["invalid"], "error")

T = "tagged_json_keys_are_canonical_and_duplicates_cannot_change_identity"
member = {"endpoint": "https://localhost:9445", "certificate_pins": ["ab" * 32]}
for key_text in ['"01"', '"+1"']:
    data = pretty(fixture()).replace(b'"1": {', key_text.encode() + b": {", 1)
    add("profile", KEYS, T, 71, "profile_load", [hexa(data)], ["invalid", None], "error",
        "the canonical-key cases applied to administrative_members")
dup = pretty(fixture()).replace(
    b'"administrative_members": {',
    b'"administrative_members": {"1": ' + S(member) + b",", 1)
add("profile", KEYS, T, 74, "profile_load", [hexa(dup)], ["invalid", None], "error",
    "a duplicate canonical key in administrative_members")


def main():
    out = os.path.join(HERE, "vectors")
    os.makedirs(out, exist_ok=True)
    for group, entries in VECTORS.items():
        with open(os.path.join(out, group + ".json"), "w", encoding="utf-8") as handle:
            json.dump(entries, handle, indent=1, ensure_ascii=False)
            handle.write("\n")
        print("%s: %d vectors" % (group, len(entries)))


if __name__ == "__main__":
    main()
