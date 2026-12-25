"""The function table shared by selftest.py and diff.py.

Every entry: name -> (callable, argument kinds, result kinds).

Argument kinds
  b   bytes                    L   nine decode limits (protocol order)
  bo  bytes or None            i   unsigned integer
  s   UTF-8 text given as bytes (a caller &str; non-UTF-8 is invalid_argument)
  so  text or None             io  integer or None
Result kinds (after the outcome)
  i   integer or None          b   bytes or None
"""

import json

from common import EXHAUSTED, INVALID_ARGUMENT, OK, Limits, Refused, check_limits, limits_from
import collections_reply
import profile
import query
import sjson
import snapshot
import staged
import tokens


def tokens_admit(data, limits):
    """tokens.rs:39-41 behind a valid Call (resources.rs:95-120)."""
    try:
        check_limits(limits)
    except Refused as refused:
        return (refused.outcome,)
    return (tokens.admit(data, limits),)


def tokens_literal(data, limits):
    """tokens.rs:279-288 behind a valid Call."""
    try:
        check_limits(limits)
    except Refused as refused:
        return (refused.outcome,)
    return (tokens.literal(data, limits),)


def encode_value(value_json, limits):
    """snapshot_decode::encode (mod.rs:22-72) of a serde_json::Value.

    The JSON is read as serde_json::Value with arbitrary_precision; text that
    is not a Value is invalid_argument (the caller cannot build it).
    """
    try:
        try:
            tree = sjson.from_slice(value_json, sjson.t_value)
        except sjson.SerdeError:
            raise Refused(INVALID_ARGUMENT)
        check_limits(limits)
        query.encode(tree, limits)
        return (OK,)
    except Refused as refused:
        return (refused.outcome,)


# ---------------------------------------------------------------------------
# niue-core point reads (kasumi_state.rs:53-63, 530-571) over the snapshot checks
# ---------------------------------------------------------------------------

MAX_POINT_READ_BYTES = 64 << 20


def point_limits(maximum):
    """niue-core point_limits(maximum)."""
    return Limits(16 << 10, maximum, maximum, 64, 262144, maximum, 4096, 1000,
                  min(maximum * 2, (1 << 64) - 1))


def point_request_json(collection, id_):
    """The ReadSnapshotRequest of one point, as serde_json writes it."""
    return json.dumps({"documents": [{"collection": collection, "id": id_}], "queries": [],
                       "time_bounds": None}, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def point_request(collection, id_, limits):
    """(outcome,): prepare_read of the point request under `limits`."""
    return snapshot.read_request(point_request_json(collection, id_), limits)


def point_response(collection, id_, response_json, maximum, incarnation_text):
    """(outcome, revision, version): point_with_native_evidence_limit's checks of one
    reply. version is 0 when the point has no document."""
    if not isinstance(maximum, int) or maximum == 0 or maximum > MAX_POINT_READ_BYTES:
        return (INVALID_ARGUMENT, None, None)
    outcome, revision = snapshot.read_response(point_request_json(collection, id_), response_json,
                                               point_limits(maximum), incarnation_text)
    if outcome != OK:
        return (outcome, None, None)
    # read_response accepted it, so these typed reads succeed.
    outer = sjson.from_slice(bytes(response_json), snapshot.t_read_outer)
    point = snapshot.typed(outer["documents"].items[0], snapshot.t_point)
    if point["document"] is None:
        return (OK, revision, 0)
    document = snapshot.typed(point["document"], snapshot.t_document)
    return (OK, revision, document["version"])


FUNCTIONS = {
    "tokens_admit": (tokens_admit, ("b", "L"), ()),
    "tokens_literal": (tokens_literal, ("b", "L"), ()),
    "encode_value": (encode_value, ("b", "L"), ()),
    "read_request": (snapshot.read_request, ("b", "L"), ()),
    "read_response": (snapshot.read_response, ("b", "b", "L", "s"), ("i",)),
    "open_response": (snapshot.open_response, ("i", "b", "L", "s"), ("i",)),
    "points_response": (snapshot.points_response, ("b", "b", "b", "L", "s"), ("i",)),
    "scan_response": (snapshot.scan_response, ("b", "s", "so", "i", "b", "L", "s"), ("i",)),
    "query_request": (query.query_request, ("b", "L"), ()),
    "query_response": (query.query_response, ("b", "io", "b", "L"), ("i", "i")),
    "collections_response": (collections_reply.collections_response, ("b", "L"), ("i",)),
    "staged_decode": (staged.staged_decode, ("b", "b"), ()),
    "profile_load": (lambda data: _profile_load(data), ("b",), ("b",)),
    "profile_binding": (profile.require_binding, ("b", "s", "s", "s", "s"), ()),
    "profile_connection": (profile.connection, ("b", "i"), ("b", "b", "b", "b", "b")),
    "point_request": (point_request, ("s", "s", "L"), ()),
    "point_response": (point_response, ("s", "s", "b", "i", "s"), ("i", "i")),
}


def _profile_load(data):
    outcome, digest = profile.load(data)
    return (outcome, None if digest is None else bytes.fromhex(digest))


def call(name, args):
    """Run one function on decoded protocol arguments.

    args are Python values: bytes, None, int, or a list of nine ints for L.
    Returns a tuple (outcome, value...) of the declared width.
    """
    fn, kinds, results = FUNCTIONS[name]
    width = 1 + len(results)
    converted = []
    for kind, value in zip(kinds, args):
        if kind == "L":
            try:
                value = limits_from(value)
            except Refused as refused:
                return (refused.outcome,) + (None,) * (width - 1)
        elif kind in ("s", "so") and value is not None:
            try:
                value = bytes(value).decode("utf-8")
            except UnicodeDecodeError:
                return (INVALID_ARGUMENT,) + (None,) * (width - 1)
        converted.append(value)
    result = fn(*converted)
    if len(result) != width:
        raise AssertionError("%s returned %r" % (name, result))
    return result
