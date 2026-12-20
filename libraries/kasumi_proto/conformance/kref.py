"""Reference decoder and view serializer for the Kasumi messages, standard library only.

The field rules are those `kasumi_proto.spec.mkt` documents: prost mode (unknown fields
skipped, last occurrence of a singular scalar, string or bytes wins, wrong wire type on a
declared field refused, a second singular message or oneof member refused) and strict
mode (canonical varints, no unknown field, no repeated singular field). Wire-level
reading is `pbref.read_field` from the prost harness.
"""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "prost" / "conformance"))
import pbref  # noqa: E402
from pbref import WireError  # noqa: E402

# kind, then the sub-message for message kinds, and the key in the result.
SCHEMA = {
    "BytesMessage": {1: ("bytes", None, "value")},
    "Document": {1: ("string", None, "id"), 2: ("uint64", None, "version"), 3: ("bytes", None, "body_json")},
    "GetResponse": {1: ("msg", "Document", "document")},
    "QueryRow": {1: ("msg", "Document", "document"), 2: ("float", None, "score")},
    "QueryResponse": {1: ("uint64", None, "revision"), 2: ("rep_msg", "QueryRow", "rows"),
                      3: ("rep_bytes", None, "aggregates_json"), 4: ("string", None, "cursor")},
    "VersionEntry": {1: ("string", None, "target_path"), 2: ("uint64", None, "revision")},
    "WriteReceipt": {1: ("uint64", None, "revision"), 2: ("string", None, "contract"),
                     3: ("rep_msg", "VersionEntry", "versions")},
    "DatabaseError": {1: ("string", None, "code"), 2: ("string", None, "message")},
    "MutationReceiptScope": {1: ("string", None, "tenant"), 2: ("string", None, "incarnation"),
                             3: ("string", None, "principal")},
    "ReceiptResponse": {1: ("oneof", "WriteReceipt", "committed"), 2: ("oneof", "DatabaseError", "rejected"),
                        3: ("string", None, "request_digest"), 4: ("msg", "MutationReceiptScope", "scope")},
    "CollectionsResponse": {1: ("rep_bytes", None, "definitions_json")},
    "Empty": {},
}


def decode(name, buf, start, end, strict):
    """Returns a dict: for string/bytes `key -> (present, start, end)`, for scalars
    `key -> (present, value)`, for messages `key -> (present, sub-dict, start, end)`,
    for repeated fields `key -> [items]`, plus `_start`. Raises WireError."""
    schema = SCHEMA[name]
    out = {"_start": start, "_outcome": 0, "_unknown": 0}
    for number, (kind, sub, key) in schema.items():
        if kind in ("string", "bytes"):
            out[key] = (False, start, start)
        elif kind in ("uint64", "float"):
            out[key] = (False, 0)
        elif kind in ("msg", "oneof"):
            out[key] = (False, empty(sub, start), start, start)
        else:
            out[key] = []
    if name == "Empty":
        if strict and start < end:
            raise WireError("UnknownField")
    pos = start
    while pos < end:
        number, wt, value, fs, fe, pos = pbref.read_field(buf, pos, end, strict)
        if number not in schema:
            if strict:
                raise WireError("UnknownField")
            out["_unknown"] += 1
            continue
        kind, sub, key = schema[number]
        if kind == "string":
            if wt != 2:
                raise WireError("WireType")
            if strict and out[key][0]:
                raise WireError("Duplicate")
            if not pbref.utf8_valid(buf[fs:fe]):
                raise WireError("Utf8")
            out[key] = (True, fs, fe)
        elif kind == "bytes":
            if wt != 2:
                raise WireError("WireType")
            if strict and out[key][0]:
                raise WireError("Duplicate")
            out[key] = (True, fs, fe)
        elif kind == "uint64":
            if wt != 0:
                raise WireError("WireType")
            if strict and out[key][0]:
                raise WireError("Duplicate")
            out[key] = (True, value)
        elif kind == "float":
            if wt != 5:
                raise WireError("WireType")
            if strict and out[key][0]:
                raise WireError("Duplicate")
            out[key] = (True, value)
        elif kind == "msg":
            if wt != 2:
                raise WireError("WireType")
            if out[key][0]:
                raise WireError("Duplicate")
            out[key] = (True, decode(sub, buf, fs, fe, strict), fs, fe)
        elif kind == "oneof":
            if wt != 2:
                raise WireError("WireType")
            if out["_outcome"] != 0:
                raise WireError("Duplicate")
            out[key] = (True, decode(sub, buf, fs, fe, strict), fs, fe)
            out["_outcome"] = number
        elif kind == "rep_msg":
            if wt != 2:
                raise WireError("WireType")
            out[key].append(decode(sub, buf, fs, fe, strict))
        else:
            if wt != 2:
                raise WireError("WireType")
            out[key].append((fs, fe))
    return out


def empty(name, start):
    return decode(name, b"", start, start, False)


# Views as the driver serializes them ------------------------------------------------------

def view(b):
    return struct.pack(">BII", 1 if b[0] else 0, b[1], b[2])


def flag(x):
    return bytes([1 if x else 0])


def doc_view(d):
    return view(d["id"]) + flag(d["version"][0]) + struct.pack(">Q", d["version"][1]) + view(d["body_json"])


def serialize(op, d):
    if op == 1:
        return view(d["value"])
    if op == 3:
        return doc_view(d)
    if op == 4:
        return flag(d["document"][0]) + doc_view(d["document"][1])
    if op == 5:
        return flag(d["document"][0]) + doc_view(d["document"][1]) + flag(d["score"][0]) + struct.pack(">I", d["score"][1])
    if op == 6:
        return (flag(d["revision"][0]) + struct.pack(">QII", d["revision"][1], len(d["rows"]), len(d["aggregates_json"]))
                + view(d["cursor"]))
    if op == 7:
        return view(d["target_path"]) + flag(d["revision"][0]) + struct.pack(">Q", d["revision"][1])
    if op == 8:
        return flag(d["revision"][0]) + struct.pack(">Q", d["revision"][1]) + view(d["contract"]) + struct.pack(">I", len(d["versions"]))
    if op == 9:
        return view(d["code"]) + view(d["message"])
    if op == 10:
        return view(d["tenant"]) + view(d["incarnation"]) + view(d["principal"])
    if op == 11:
        c = d["committed"]
        w = c[1]
        r = d["rejected"][1]
        s = d["scope"][1]
        return (bytes([d["_outcome"]]) + struct.pack(">II", c[2], c[3])
                + flag(w["revision"][0]) + struct.pack(">Q", w["revision"][1]) + view(w["contract"]) + struct.pack(">I", len(w["versions"]))
                + view(r["code"]) + view(r["message"]) + view(d["request_digest"]) + flag(d["scope"][0])
                + view(s["tenant"]) + view(s["incarnation"]) + view(s["principal"]))
    if op == 12:
        return struct.pack(">I", len(d["definitions_json"]))
    if op == 13:
        return struct.pack(">I", d["_unknown"])
    raise ValueError(op)


OP_MESSAGE = {1: "BytesMessage", 3: "Document", 4: "GetResponse", 5: "QueryRow", 6: "QueryResponse",
              7: "VersionEntry", 8: "WriteReceipt", 9: "DatabaseError", 10: "MutationReceiptScope",
              11: "ReceiptResponse", 12: "CollectionsResponse", 13: "Empty"}

ERRORS = ["Truncated", "VarintOverflow", "NonCanonical", "InvalidKey", "FieldNumber", "WireType",
          "LengthOverrun", "Utf8", "Duplicate", "UnknownField", "Missing", "Limit"]


def expected(op, buf, strict):
    try:
        d = decode(OP_MESSAGE[op], buf, 0, len(buf), strict)
    except WireError as e:
        return ERRORS.index(e.kind) + 1, b""
    return 0, serialize(op, d)


def envelope(buf, start, end, maximum):
    """`snapshot_decode/transport.rs::envelope`, with the error split of the Makoto port."""
    if start == end or buf[start] != 10:
        return ERRORS.index("Missing") + 1, b""
    try:
        n, p = pbref.read_varint(buf, start + 1, end, True)
    except WireError as e:
        return ERRORS.index(e.kind) + 1, b""
    if n > maximum:
        return ERRORS.index("Limit") + 1, b""
    if n != end - p:
        return ERRORS.index("LengthOverrun") + 1, b""
    return 0, struct.pack(">II", p, end)
