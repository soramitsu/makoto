"""Collections reply (kasumi-client src/literal_decode/wire.rs:132-155 and
json.rs:22-86, 136-149), after JsonReadOptions::admit (resources.rs:157-170)
and the protobuf size check (transport.rs:86-93).

The file is not called collections.py: a script run from this directory
would then shadow the standard library's `collections` (imported by
functools, re and namedtuple users) and nothing would import.
"""

from common import DATA_LOSS, EXHAUSTED, OK, Refused, check_limits, protobuf_message
import query
import sjson
import tokens
from sjson import (REQUIRED, SerdeError, default, t_bool, t_option, t_seq, t_str, t_struct,
                   t_unit_enum)

# kasumi-types src/lib.rs:546-583, history.rs:24-29
t_text_index = t_struct([("analyzer", t_unit_enum(("unicode_v1", "english_v1", "japanese_v1")),
                          REQUIRED)], True)
t_index_field = t_struct([
    ("path", t_str, REQUIRED),
    ("kind", t_unit_enum(("string", "number", "boolean", "decimal", "string_array",
                          "number_array")), REQUIRED),
], True)
t_index_definition = t_struct([
    ("name", t_str, REQUIRED),
    ("fields", t_seq(t_index_field), REQUIRED),
    ("unique", t_bool, default(False)),
    ("text", t_option(t_text_index), default(None)),
], True)
t_write_mode = t_unit_enum(("mutable", "append_only"))
t_retention = t_unit_enum(("operational", "archivable_history"))


def _object(node):
    """json.rs:22-44: a map of unique keys to raw values (map form only)."""
    if node.kind != "obj":
        raise Refused(DATA_LOSS)
    fields = {}
    for k, v in node.items:
        if not k.ok or k.val in fields:
            raise Refused(DATA_LOSS)
        fields[k.val] = v
    return fields


def _field(fields, name, t):
    node = fields.pop(name, None)
    if node is None:
        raise Refused(DATA_LOSS)  # missing typed JSON field
    try:
        return t(node, "d", 0)
    except SerdeError:
        raise Refused(DATA_LOSS)


def definition(data, node, limits):
    """json.rs:136-149, in its field order."""
    fields = _object(node)
    _field(fields, "name", t_str)
    _field(fields, "write_mode", t_write_mode)
    _field(fields, "retention_class", t_retention)
    schema = fields.pop("schema", None)
    if schema is None:
        raise Refused(DATA_LOSS)
    tokens.literal_raw(data[schema.start:schema.end], limits)
    _field(fields, "indexes", t_seq(t_index_definition))
    _field(fields, "strict_read_audit", t_bool)
    if fields:
        raise Refused(DATA_LOSS)  # unknown typed JSON field


def collections_response(response, limits):
    """(outcome, count)."""
    try:
        check_limits(limits)
        protobuf_message(response, limits)
        fields = query.Fields(response)
        budget = tokens.TokenBudget()
        count = 0
        while True:
            item = fields.next()
            if item is None:
                break
            key, (kind, value) = item
            if key != 1 or kind != "bytes":
                raise Refused(DATA_LOSS)
            if count >= limits.max_rows:
                raise Refused(EXHAUSTED)
            tokens.admit_with_raw(value, limits, budget)
            try:
                node = sjson.parse(value)
            except SerdeError:
                raise Refused(DATA_LOSS)
            definition(value, node, limits)
            count += 1
        return (OK, count)
    except Refused as refused:
        return (refused.outcome, None)


def pb_collections(definitions):
    """prost CollectionsResponse: repeated bytes definitions_json = 1."""
    return b"".join(query.pb_bytes(1, d) for d in definitions)
