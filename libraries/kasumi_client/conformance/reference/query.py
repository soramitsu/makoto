"""Ordinary query requests and protobuf query replies.

query_request  : literal_decode/mod.rs:53-76 (prepare_query) after
                 JsonReadOptions::admit (resources.rs:157-170).
query_response : prepare_query or prepare_query_page (mod.rs:77-99), the
                 protobuf size check (transport.rs:86-93) and wire::query
                 (literal_decode/wire.rs:11-131, 188-275).

The request arrives as QueryRequest JSON and is read with stock serde
semantics (kasumi-types src/query.rs:272-517, 541-817). A request that does
not deserialize is refused locally (invalid_argument): the Rust takes a
typed QueryRequest, so it cannot be built at all.
"""

import math
import struct

from common import (DATA_LOSS, EXHAUSTED, INVALID_ARGUMENT, OK, U64_MAX, Refused,
                    check_limits, protobuf_message)
import sjson
import tokens
from sjson import (NONE, REQUIRED, SerdeError, default, enter, fail, t_bool, t_i64,
                   t_option, t_seq, t_str, t_struct, t_u8, t_unit_enum, t_usize)

DEFAULT_LIMIT = 100  # query.rs:820

# ---------------------------------------------------------------------------
# QueryRequest model (query.rs)
# ---------------------------------------------------------------------------

OPERATORS = ("eq", "ne", "gt", "gte", "lt", "lte", "in", "nin", "exists", "contains")
_VALUE_OPS = ("eq", "ne", "gt", "gte", "lt", "lte", "contains")


def _present(node, mode, depth):
    # query.rs:403-405: `null` is a value, not an omitted operator.
    return sjson.value_tree(node)


def _values(node, mode, depth):
    if node.kind != "arr":
        fail("expected value array")
    return [sjson.value_tree(x) for x in node.items]


# query.rs:407-430 (read from buffered Content through MapAccessDeserializer)
_OPERATORS = t_struct(
    [(name, _present, sjson.default(None)) for name in ("eq", "ne", "gt", "gte", "lt", "lte")]
    + [("in", t_option(_values), sjson.default(None)),
       ("nin", t_option(_values), sjson.default(None)),
       ("exists", t_option(t_bool), sjson.default(None)),
       ("contains", _present, sjson.default(None))],
    True)


def t_condition(node, mode, depth):
    """query.rs:451-498: untagged ConditionInput over buffered Content."""
    sjson.buffer_content(node, depth)
    if node.kind == "obj":
        try:
            ops = _OPERATORS(node, "c", depth)
        except SerdeError:
            fail("an object condition that is not an operator object")
        if all(ops[name] is None for name in OPERATORS):
            fail("a field condition requires at least one operator")
        return ops
    if node.kind == "arr":
        fail("a filter value cannot be an array")
    ops = {name: None for name in OPERATORS}
    ops["eq"] = sjson.value_tree(node)
    return ops


EMPTY_FILTER = {"fields": {}, "and": [], "or": [], "not": None}


def t_filter(node, mode, depth):
    """query.rs:295-348."""
    if node.kind != "obj":
        fail("filter must be an object")
    inner = enter(mode, depth)
    out = {"fields": {}, "and": [], "or": [], "not": None}
    seen = set()
    for k, v in node.items:
        if not k.ok:
            fail("invalid key")
        key = k.val
        if key.startswith("/"):
            if key in out["fields"]:
                fail("duplicate filter field")
            out["fields"][key] = t_condition(v, mode, inner)
            continue
        if key not in ("and", "or", "not"):
            fail("unknown filter key")
        if key in seen:
            fail("duplicate filter key")
        seen.add(key)
        if key == "not":
            out["not"] = t_filter(v, mode, inner)
        else:
            filters = t_seq(t_filter)(v, mode, inner)
            if not filters:
                fail("combinator requires at least one filter")
            out[key] = filters
    return out


def filter_is_all(f):
    return not f["fields"] and not f["and"] and not f["or"] and f["not"] is None


def t_sort(node, mode, depth):
    """query.rs:550-567; the sort serialises back to the same text."""
    key = t_str(node, mode, depth)
    field = key[1:] if key.startswith("-") else key
    if not field.startswith("/"):
        fail("invalid sort key")
    return key


_AGG_INPUT = t_struct(
    [(name, t_option(t_str), NONE) for name in ("count", "sum", "min", "max", "avg")]
    + [("scale", t_option(t_i64), NONE)], True)


def t_aggregation(node, mode, depth):
    """query.rs:634-676."""
    data = _AGG_INPUT(node, mode, depth)
    named = [(fn, data[fn]) for fn in ("count", "sum", "min", "max", "avg") if data[fn] is not None]
    if len(named) != 1:
        fail("an aggregate names exactly one function")
    fn, field = named[0]
    if field == "*":
        if fn != "count":
            fail("only count accepts *")
        field = None
    return (fn, field, data["scale"])


def t_aggregates(node, mode, depth):
    """query.rs:795-817 unique_aggregates."""
    if node.kind != "obj":
        fail("aggregates must be an object")
    inner = enter(mode, depth)
    out = {}
    for k, v in node.items:
        if not k.ok:
            fail("invalid key")
        aggregate = t_aggregation(v, mode, inner)
        if k.val in out:
            fail("duplicate aggregate")
        out[k.val] = aggregate
    return out


t_text_search = t_struct([
    ("index", t_str, REQUIRED),
    ("query", t_str, REQUIRED),
    ("mode", t_unit_enum(("terms", "phrase", "prefix", "fuzzy")), default("terms")),
    ("distance", t_option(t_u8), default(None)),
], True)

t_query_request = t_struct([
    ("collection", t_str, REQUIRED),
    ("filter", t_filter, default(EMPTY_FILTER)),
    ("search", t_option(t_text_search), default(None)),
    ("sort", t_seq(t_sort), default([])),
    ("select", t_seq(t_str), default([])),
    ("group_by", t_seq(t_str), default([])),
    ("aggregate", t_aggregates, default({})),
    ("limit", t_option(t_usize), default(None)),
    ("cursor", t_option(t_str), default(None)),
    ("paging", t_unit_enum(("snapshot", "seek")), default("snapshot")),
    ("allow_scan", t_bool, default(False)),
], True)


def page_size(q):
    return q["limit"] if q["limit"] is not None else DEFAULT_LIMIT


def is_aggregate(q):
    return bool(q["aggregate"])


def result_limit(q):
    return q["limit"] if is_aggregate(q) else page_size(q)


# --- Serialize impls (query.rs:272-293, 367-400, 541-548, 623-632, 736-771) ---

def condition_tree(c):
    eq = c["eq"]
    only_eq = all(c[name] is None for name in OPERATORS if name != "eq")
    if eq is not None and only_eq and eq[0] not in ("map", "seq"):
        return eq
    entries = []
    for name in ("eq", "ne", "gt", "gte", "lt", "lte"):
        if c[name] is not None:
            entries.append((("str", name), c[name]))
    for name in ("in", "nin"):
        if c[name] is not None:
            entries.append((("str", name), ("seq", c[name])))
    if c["exists"] is not None:
        entries.append((("str", "exists"), ("bool", c["exists"])))
    if c["contains"] is not None:
        entries.append((("str", "contains"), c["contains"]))
    return ("map", None, entries)


def filter_tree(f):
    entries = [(("str", path), condition_tree(f["fields"][path]))
               for path in sorted(f["fields"], key=sjson.utf8_key)]
    if f["and"]:
        entries.append((("str", "and"), ("seq", [filter_tree(x) for x in f["and"]])))
    if f["not"] is not None:
        entries.append((("str", "not"), filter_tree(f["not"])))
    if f["or"]:
        entries.append((("str", "or"), ("seq", [filter_tree(x) for x in f["or"]])))
    return ("map", len(entries), entries)


def aggregation_tree(a):
    fn, field, scale = a
    entries = [(("variant", fn), ("str", field if field is not None else "*"))]
    if scale is not None:
        entries.append((("str", "scale"), ("i64", scale)))
    return ("map", None, entries)


def query_tree(q):
    fields = [("collection", ("str", q["collection"]))]
    if not filter_is_all(q["filter"]):
        fields.append(("filter", filter_tree(q["filter"])))
    if q["search"] is not None:
        s = q["search"]
        inner = [("index", ("str", s["index"])), ("query", ("str", s["query"]))]
        if s["mode"] != "terms":
            inner.append(("mode", ("variant", s["mode"])))
        if s["distance"] is not None:
            inner.append(("distance", ("some", ("u64", s["distance"]))))
        fields.append(("search", ("some", ("struct", "TextSearch", inner))))
    for name in ("sort", "select", "group_by"):
        if q[name]:
            fields.append((name, ("seq", [("str", x) for x in q[name]])))
    if q["aggregate"]:
        aliases = sorted(q["aggregate"], key=sjson.utf8_key)
        fields.append(("aggregate", ("map", len(aliases),
                                     [(("str", a), aggregation_tree(q["aggregate"][a])) for a in aliases])))
    if q["limit"] is not None:
        fields.append(("limit", ("some", ("u64", q["limit"]))))
    if q["cursor"] is not None:
        fields.append(("cursor", ("some", ("str", q["cursor"]))))
    if q["paging"] != "snapshot":
        fields.append(("paging", ("variant", q["paging"])))
    if q["allow_scan"]:
        fields.append(("allow_scan", ("bool", True)))
    return ("struct", "QueryRequest", fields)


def parse_request(data, t):
    try:
        return sjson.from_slice(data, t)
    except SerdeError:
        raise Refused(INVALID_ARGUMENT)


def encode(tree, limits):
    """snapshot_decode/mod.rs:22-72: structural walk, then the byte limit."""
    if not sjson.walk_ok(tree, limits):
        raise Refused(EXHAUSTED)
    if len(sjson.json_bytes(tree)) > limits.max_request_bytes:
        raise Refused(EXHAUSTED)


# ---------------------------------------------------------------------------
# Protobuf traversal (wire.rs)
# ---------------------------------------------------------------------------

class Fields:
    """wire.rs:16-66."""

    def __init__(self, data):
        self.d = bytes(data)
        self.i = 0

    def varint(self):
        value = 0
        for shift in range(0, 64, 7):
            if self.i >= len(self.d):
                raise Refused(DATA_LOSS)
            byte = self.d[self.i]
            self.i += 1
            if shift == 63 and byte > 1:
                raise Refused(DATA_LOSS)
            value |= (byte & 127) << shift
            if byte < 128:
                if shift != 0 and byte == 0:
                    raise Refused(DATA_LOSS)
                return value
        raise Refused(DATA_LOSS)

    def take(self, length):
        if length > len(self.d) - self.i:
            raise Refused(DATA_LOSS)
        value = self.d[self.i:self.i + length]
        self.i += length
        return value

    def next(self):
        if self.i >= len(self.d):
            return None
        key = self.varint()
        if key >> 3 == 0:
            raise Refused(DATA_LOSS)
        kind = key & 7
        if kind == 0:
            value = ("varint", self.varint())
        elif kind == 2:
            value = ("bytes", self.take(self.varint()))
        elif kind == 5:
            value = ("fixed32", int.from_bytes(self.take(4), "little"))
        else:
            raise Refused(DATA_LOSS)
        return key >> 3, value


def text(data, limits):
    """wire.rs:67-72."""
    if len(data) > limits.max_string_bytes:
        raise Refused(EXHAUSTED)
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(DATA_LOSS)


def document_fields(data, score, limits):
    """wire.rs:103-131."""
    fields = Fields(data)
    ident = version = body = None
    while True:
        item = fields.next()
        if item is None:
            break
        key, (kind, value) = item
        if key == 1 and kind == "bytes" and ident is None:
            ident = text(value, limits)
        elif key == 2 and kind == "varint" and version is None:
            version = value
        elif key == 3 and kind == "bytes" and body is None:
            body = value
        else:
            raise Refused(DATA_LOSS)
    if not ident:
        raise Refused(DATA_LOSS)
    if not version:
        raise Refused(DATA_LOSS)
    if body is None:
        raise Refused(DATA_LOSS)
    return ident, version, body, score


def row(data, limits):
    """wire.rs:79-102."""
    fields = Fields(data)
    document = score = None
    while True:
        item = fields.next()
        if item is None:
            break
        key, (kind, value) = item
        if key == 1 and kind == "bytes" and document is None:
            document = value
        elif key == 2 and kind == "fixed32" and score is None:
            if (value >> 23) & 0xFF == 0xFF:
                raise Refused(DATA_LOSS)  # not finite
            score = struct.unpack("<f", value.to_bytes(4, "little"))[0]
        else:
            raise Refused(DATA_LOSS)
    if document is None:
        raise Refused(DATA_LOSS)
    return document_fields(document, score, limits)


def literal(data, limits):
    tokens.literal_raw(data, limits)


def wire_query(data, request, expected_revision, limits):
    """wire.rs:188-275. Returns (revision, row count)."""
    aggregate = is_aggregate(request)
    limit = result_limit(request)
    limit = min(limit if limit is not None else limits.max_rows, limits.max_rows)
    fields = Fields(data)
    revision = cursor = None
    rows = aggregates = 0
    budget = tokens.TokenBudget()
    while True:
        item = fields.next()
        if item is None:
            break
        key, (kind, value) = item
        if key == 1 and kind == "varint" and revision is None:
            revision = value
        elif key == 2 and kind == "bytes":
            rows += 1
            if aggregate:
                raise Refused(DATA_LOSS)
            if rows > limit:
                raise Refused(EXHAUSTED)
            ident, version, body, score = row(value, limits)
            budget.metadata_raw(len(ident.encode("utf-8")), 8, limits)
            tokens.admit_with_raw(body, limits, budget)
        elif key == 3 and kind == "bytes":
            aggregates += 1
            if not aggregate:
                raise Refused(DATA_LOSS)
            if aggregates > limit:
                raise Refused(EXHAUSTED)
            tokens.admit_with_raw(value, limits, budget)
        elif key == 4 and kind == "bytes" and cursor is None:
            cursor = text(value, limits)
            budget.metadata_raw(len(value), 1, limits)
        else:
            raise Refused(DATA_LOSS)
    if aggregate and cursor is not None:
        raise Refused(DATA_LOSS)
    revision = revision if revision is not None else 0
    if expected_revision is not None and expected_revision != revision:
        raise Refused(DATA_LOSS)
    fields = Fields(data)
    ids = set()
    while True:
        item = fields.next()
        if item is None:
            break
        key, (kind, value) = item
        if key == 2 and kind == "bytes":
            ident, version, body, score = row(value, limits)
            if version > revision or ident in ids:
                raise Refused(DATA_LOSS)
            ids.add(ident)
            literal(body, limits)
        elif key == 3 and kind == "bytes":
            literal(value, limits)
    return revision, rows


# ---------------------------------------------------------------------------
# Entry points
# ---------------------------------------------------------------------------

def query_request(request_json, limits):
    """(outcome,): JsonReadOptions::admit then prepare_query."""
    try:
        request = parse_request(request_json, t_query_request)
        check_limits(limits)
        encode(query_tree(request), limits)
        limit = result_limit(request)
        if limit is not None and limit > limits.max_rows:
            raise Refused(EXHAUSTED)
        return (OK,)
    except Refused as refused:
        return (refused.outcome,)


def query_response(request_json, page_revision, response, limits):
    """(outcome, revision, row_count).

    page_revision None: the first page (prepare_query, no expected revision).
    page_revision int : a continuation (prepare_query_page); the request's own
                        cursor is the page cursor, and a request without one is
                        refused locally (invalid_argument).
    """
    try:
        request = parse_request(request_json, t_query_request)
        if page_revision is not None and not 0 <= page_revision <= U64_MAX:
            raise Refused(INVALID_ARGUMENT)
        check_limits(limits)
        if page_revision is None:
            encode(query_tree(request), limits)
            limit = result_limit(request)
            if limit is not None and limit > limits.max_rows:
                raise Refused(EXHAUSTED)
        else:
            if request["cursor"] is None:
                raise Refused(INVALID_ARGUMENT)
            encode(query_tree(request), limits)
            size = page_size(request)
            if size == 0 or size > limits.max_rows:
                raise Refused(EXHAUSTED)
        protobuf_message(response, limits)
        revision, rows = wire_query(response, request, page_revision, limits)
        return (OK, revision, rows)
    except Refused as refused:
        return (refused.outcome, None, None)


# ---------------------------------------------------------------------------
# prost encoders used by vectors and the harness
# ---------------------------------------------------------------------------

def pb_varint(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def pb_bytes(field, data):
    return pb_varint(field << 3 | 2) + pb_varint(len(data)) + bytes(data)


def pb_document(ident, version, body):
    out = b""
    if ident:
        out += pb_bytes(1, ident.encode("utf-8"))
    if version:
        out += pb_varint(2 << 3) + pb_varint(version)
    if body:
        out += pb_bytes(3, body)
    return out


def pb_row(ident, version, body, score=None):
    out = pb_bytes(1, pb_document(ident, version, body))
    if score is not None:
        out += pb_varint(2 << 3 | 5) + struct.pack("<f", score)
    return out


def pb_query_response(revision, rows=(), aggregates=(), cursor=None):
    """prost QueryResponse: revision 1, rows 2, aggregates_json 3, cursor 4."""
    out = b""
    if revision:
        out += pb_varint(1 << 3) + pb_varint(revision)
    for r in rows:
        out += pb_bytes(2, r)
    for a in aggregates:
        out += pb_bytes(3, a)
    if cursor is not None:
        out += pb_bytes(4, cursor.encode("utf-8"))
    return out
