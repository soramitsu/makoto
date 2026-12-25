"""Differential harness: the Python reference against a driver for the port.

    diff.py DRIVER [--cases N] [--seed S] [--max-print K] [--funcs F1,F2,...]
    diff.py --reference-only [--cases N] [--seed S]

DRIVER is one command line (split like a shell would, no shell is run). The
harness starts it once, writes one request line per case to its stdin and
reads exactly one response line per request from its stdout. When the
cases are done it closes stdin; the driver should then exit.

Line protocol (ASCII, one line each, '\\n' terminated, fields separated by
one space):

  Request:  FUNC arg1 arg2 ...
  Response: R outcome [value ...]

  bytes        lowercase hex; "=" is empty bytes; "-" is None (absent)
  text (&str)  its UTF-8 bytes as above (non-UTF-8 text is the caller's
               error: invalid_argument)
  integers     decimal; "-" is None
  limits       nine decimal fields in place, in this order:
               max_request_bytes max_wire_bytes max_json_bytes max_depth
               max_nodes max_string_bytes max_number_bytes max_rows
               max_decoded_bytes
  outcome      ok | data_loss | resource_exhausted | invalid_argument | invalid
  values       as for arguments; "-" when the outcome is not ok

Functions (arguments -> values after the outcome):

  tokens_admit        data limits                         ->
  tokens_literal      data limits                         ->
  encode_value        value_json limits                   ->
  read_request        request_json limits                 ->
  read_response       request_json response_json limits incarnation  -> revision
  open_response       ttl_ms response_json limits incarnation         -> revision
  points_response     lease_json documents_json response_json limits incarnation -> revision
  scan_response       lease_json collection after|- limit response_json limits incarnation -> rows
  query_request       request_json limits                 ->
  query_response      request_json page_revision|- response_protobuf limits -> revision rows
  collections_response response_protobuf limits           -> count
  staged_decode       response_json expected_reference_json ->
  profile_load        profile_bytes                       -> sha256
  profile_binding     profile_bytes tenant incarnation principal family_id ->
  profile_connection  profile_bytes administrative(0|1)   -> endpoint pins certificate private_key server_ca

  (revision: the decoded snapshot or query revision; rows and count: the
  number of rows or collections decoded; pins: the sorted distinct 32-byte
  pins concatenated; incarnation,
  family_id: UUID text; response_json is the JSON the server put in the
  snapshot envelope.)

Cases, in this order:
  1. every vector in vectors/*.json;
  2. limit edges of every vector: for each of the nine limits, the smallest
     value that still gives the vector's outcome is measured with the
     reference (binary search with the other limits held), and the vector
     runs at that value and one either side (duplicates dropped);
  3. N seeded mutations of the vectors (Python's random.Random(S), so a seed
     reproduces the same cases): byte flips, truncation, duplicated keys,
     unknown fields, removed fields, null values, reordered fields, number
     and string edges, swapped and duplicated array elements, swapped ids,
     out-of-order and altered ids, protobuf field swaps, duplicates, unknown
     fields, revision and row-id changes, JSON mutations inside protobuf
     bytes fields; a fifth of them then run at the limit edges of one limit.

`--funcs` keeps only the cases of the named functions (for a driver that ports some of
them, e.g. the profile driver: `--funcs profile_load,profile_binding`).

Each disagreement prints one line:
  DIFF <case> <kind> | <request line> | ref: <R line> | got: <R line>
followed by a summary. One difference is documented (NOTES.md, "Stricter than the
Rust", 1) and prints STRICT-URL instead of DIFF: the reference accepts a profile, the
port answers `invalid`, and the same profile with nothing changed but the characters of
an endpoint's host that WHATWG allows and the `url` library's strict profile does not
(`HOST_EXTRA`), each replaced by a letter, is accepted by both with the same answer.
Exit status: 0 all agree but for those, 1 disagreement or reference crash, 2 driver
protocol failure.
"""

import argparse
import os
import random
import re
import shlex
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import api  # noqa: E402
import query  # noqa: E402
import selftest  # noqa: E402
import sjson  # noqa: E402

LIMIT_NAMES = ("max_request_bytes", "max_wire_bytes", "max_json_bytes", "max_depth", "max_nodes",
               "max_string_bytes", "max_number_bytes", "max_rows", "max_decoded_bytes")

# Which argument is the peer-controlled reply (mutated most often).
REPLY_ARG = {
    "tokens_admit": 0, "tokens_literal": 0, "encode_value": 0, "read_request": 0,
    "read_response": 1, "open_response": 1, "points_response": 2, "scan_response": 4,
    "query_request": 0, "query_response": 2, "collections_response": 0, "staged_decode": 0,
    "profile_load": 0, "profile_binding": 0, "profile_connection": 0,
    "point_request": 1, "point_response": 2,
}
PROTOBUF_ARG = {("query_response", 2), ("collections_response", 0)}


# ---------------------------------------------------------------------------
# Protocol encoding
# ---------------------------------------------------------------------------

def enc_value(kind, value):
    if value is None:
        return ["-"]
    if kind == "L":
        return [str(int(v)) for v in value]
    if kind in ("i", "io"):
        return [str(int(value))]
    data = bytes(value)
    return ["=" if not data else data.hex()]


def request_line(func, args):
    kinds = api.FUNCTIONS[func][1]
    fields = [func]
    for kind, value in zip(kinds, args):
        fields.extend(enc_value(kind, value))
    return " ".join(fields)


def response_line(result, func):
    kinds = api.FUNCTIONS[func][2]
    fields = ["R", result[0]]
    for kind, value in zip(kinds, result[1:]):
        fields.extend(enc_value(kind, value))
    return " ".join(fields)


# ---------------------------------------------------------------------------
# JSON mutations (structure-aware, via the reference's own parser)
# ---------------------------------------------------------------------------

def nodes_of(root):
    out = []
    stack = [root]
    while stack:
        node = stack.pop()
        out.append(node)
        if node.kind == "arr":
            stack.extend(node.items)
        elif node.kind == "obj":
            for k, v in node.items:
                stack.append(v)
    return out


def splice(data, node, text):
    return data[:node.start] + text + data[node.end:]


def rebuild_obj(data, members):
    return b"{" + b",".join(data[k.start:v.end] if isinstance(k, sjson.Node) else k
                            for k, v in members) + b"}"


def member_bytes(data, k, v):
    return data[k.start:v.end]


def json_mutation(data, rng):
    """Returns (kind, new bytes) or None if the text is not JSON."""
    try:
        root = sjson.parse(data)
    except sjson.SerdeError:
        return None
    nodes = nodes_of(root)
    objects = [n for n in nodes if n.kind == "obj"]
    arrays = [n for n in nodes if n.kind == "arr" and len(n.items) >= 2]
    numbers = [n for n in nodes if n.kind == "num"]
    strings = [n for n in nodes if n.kind == "str"]
    ids = []
    for obj in objects:
        for k, v in obj.items:
            if k.val in ("id", "next_after_id", "lease_id", "incarnation") and v.kind == "str":
                ids.append(v)
    choices = []
    if objects:
        choices += ["dup_key", "unknown_field", "remove_field", "null_value", "reorder_fields"]
    if arrays:
        choices += ["swap_elements", "dup_element"]
    if numbers:
        choices += ["number_edge"]
    if ids:
        choices += ["swap_ids", "order_ids", "order_ids"]
    if strings:
        choices += ["string_edge"]
    if not choices:
        return None
    kind = rng.choice(choices)
    if kind in ("dup_key", "remove_field", "null_value", "reorder_fields"):
        candidates = [o for o in objects if o.items]
        if not candidates:
            return None
        obj = rng.choice(candidates)
        members = [member_bytes(data, k, v) for k, v in obj.items]
        index = rng.randrange(len(members))
        if kind == "dup_key":
            members.insert(index + 1, members[index])
        elif kind == "remove_field":
            del members[index]
        elif kind == "null_value":
            k, v = obj.items[index]
            members[index] = data[k.start:k.end] + b":null"
        else:
            rng.shuffle(members)
        return kind, splice(data, obj, b"{" + b",".join(members) + b"}")
    if kind == "unknown_field":
        obj = rng.choice(objects)
        members = [member_bytes(data, k, v) for k, v in obj.items]
        members.insert(rng.randrange(len(members) + 1),
                       rng.choice([b'"zz_unknown":0', b'"x":null', b'"$serde_json::private::Number":"1"']))
        return kind, splice(data, obj, b"{" + b",".join(members) + b"}")
    if kind in ("swap_elements", "dup_element"):
        arr = rng.choice(arrays)
        items = [data[x.start:x.end] for x in arr.items]
        i, j = rng.sample(range(len(items)), 2)
        if kind == "swap_elements":
            items[i], items[j] = items[j], items[i]
        else:
            items.insert(j, items[i])
        return kind, splice(data, arr, b"[" + b",".join(items) + b"]")
    if kind == "number_edge":
        node = rng.choice(numbers)
        edge = rng.choice([b"0", b"-0", b"1", b"1.0", b"-1", b"4", b"5", b"3", b"18446744073709551615",
                           b"18446744073709551616", b"9223372036854775808", b"1e400", b"1e-400",
                           b"4e0", b"0.5", b"1E2", b"340282366920938463463374607431768211456"])
        return kind, splice(data, node, edge)
    if kind == "swap_ids":
        if len(ids) >= 2:
            a, b = rng.sample(ids, 2)
            first, second = sorted((a, b), key=lambda n: n.start)
            ta, tb = data[first.start:first.end], data[second.start:second.end]
            return kind, (data[:first.start] + tb + data[first.end:second.start] + ta
                          + data[second.end:])
        node = ids[0]
        return kind, splice(data, node, b'"' + rng.choice([b"", b"a", b"b", b"z"]) + b'"')
    if kind == "order_ids":
        node = rng.choice(ids)
        value = node.val.encode("utf-8", "surrogateescape")
        variant = rng.choice([b"", b"0" + value, value + b"0", b"~" + value, value[:-1],
                              value.upper(), b"a", b"b"])
        return kind, splice(data, node, b'"' + variant.replace(b"\\", b"\\\\").replace(b'"', b'\\"') + b'"')
    node = rng.choice(strings)
    edge = rng.choice([b'""', b'"\\ud800"', b'"\\u0000"', b'"\\ud83d\\ude00"', b'"\xc3\xa9"',
                       b'"\\u00e9"', b'"x"', b'"' + b"y" * 300 + b'"'])
    return "string_edge", splice(data, node, edge)


# ---------------------------------------------------------------------------
# Protobuf mutations (QueryResponse and CollectionsResponse shapes)
# ---------------------------------------------------------------------------

def pb_fields(data):
    """Tolerant top-level split: [(field, wire_type, raw_value_bytes)] or None."""
    out = []
    i = 0
    try:
        while i < len(data):
            key, i = read_varint(data, i)
            field, wt = key >> 3, key & 7
            if wt == 0:
                start = i
                _, i = read_varint(data, i)
                out.append((field, wt, data[start:i]))
            elif wt == 2:
                length, i = read_varint(data, i)
                if i + length > len(data):
                    return None
                out.append((field, wt, data[i:i + length]))
                i += length
            elif wt == 5:
                if i + 4 > len(data):
                    return None
                out.append((field, wt, data[i:i + 4]))
                i += 4
            else:
                return None
    except IndexError:
        return None
    return out


def read_varint(data, i):
    value = 0
    shift = 0
    while True:
        byte = data[i]
        i += 1
        value |= (byte & 0x7F) << shift
        if byte < 0x80:
            return value, i
        shift += 7
        if shift > 70:
            raise IndexError()


def pb_join(fields):
    out = b""
    for field, wt, raw in fields:
        out += query.pb_varint(field << 3 | wt)
        if wt == 2:
            out += query.pb_varint(len(raw))
        out += raw
    return out


def protobuf_mutation(data, rng, func):
    fields = pb_fields(data)
    if fields is None:
        return None
    choices = ["pb_unknown_field", "pb_dup_field"]
    if len(fields) >= 2:
        choices += ["pb_swap_fields"]
    json_slots = []      # paths to JSON-bearing bytes
    for index, (field, wt, raw) in enumerate(fields):
        if wt != 2:
            continue
        if func == "collections_response" and field == 1:
            json_slots.append((index,))
        elif func == "query_response" and field == 3:
            json_slots.append((index,))
        elif func == "query_response" and field == 2:
            row = pb_fields(raw)
            if row:
                for r_index, (rf, rwt, rraw) in enumerate(row):
                    if rf == 1 and rwt == 2:
                        doc = pb_fields(rraw)
                        if doc:
                            for d_index, (df, dwt, draw) in enumerate(doc):
                                if df == 3 and dwt == 2:
                                    json_slots.append((index, r_index, d_index))
                                if df == 1 and dwt == 2:
                                    choices.append("pb_row_id")
    if json_slots:
        choices += ["pb_json", "pb_json", "pb_json"]
    if any(f == 1 and wt == 0 for f, wt, _ in fields):
        choices.append("pb_revision")
    kind = rng.choice(choices)
    if kind == "pb_unknown_field":
        fields.insert(rng.randrange(len(fields) + 1),
                      rng.choice([(5, 0, b"\x00"), (15, 2, b"x"), (2, 5, b"\x00\x00\x80\x7f"),
                                  (4, 2, b"cursor"), (1, 2, b"\x01")]))
        return kind, pb_join(fields)
    if kind == "pb_dup_field":
        if not fields:
            return kind, pb_join([(1, 0, b"\x04")])
        index = rng.randrange(len(fields))
        fields.insert(index, fields[index])
        return kind, pb_join(fields)
    if kind == "pb_swap_fields":
        i, j = rng.sample(range(len(fields)), 2)
        fields[i], fields[j] = fields[j], fields[i]
        return kind, pb_join(fields)
    if kind == "pb_revision":
        for index, (f, wt, raw) in enumerate(fields):
            if f == 1 and wt == 0:
                fields[index] = (1, 0, query.pb_varint(rng.choice([0, 1, 3, 4, 5, 1 << 63])))
        return kind, pb_join(fields)
    if kind == "pb_row_id":
        rows = [i for i, (f, wt, raw) in enumerate(fields) if f == 2 and wt == 2]
        index = rng.choice(rows)
        row = pb_fields(fields[index][2]) or []
        for r_index, (rf, rwt, rraw) in enumerate(row):
            if rf == 1 and rwt == 2:
                doc = pb_fields(rraw) or []
                for d_index, (df, dwt, draw) in enumerate(doc):
                    if df == 1 and dwt == 2:
                        doc[d_index] = (1, 2, rng.choice([b"", b"id-0", b"id-1", b"\xff", b"x" * 70000]))
                row[r_index] = (1, 2, pb_join(doc))
        fields[index] = (2, 2, pb_join(row))
        return kind, pb_join(fields)
    path = rng.choice(json_slots)
    if len(path) == 1:
        raw = fields[path[0]][2]
        mutated = json_mutation(raw, rng)
        new = mutated[1] if mutated else raw[:rng.randrange(len(raw) + 1)]
        fields[path[0]] = (fields[path[0]][0], 2, new)
        return kind, pb_join(fields)
    index, r_index, d_index = path
    row = pb_fields(fields[index][2])
    doc = pb_fields(row[r_index][2])
    raw = doc[d_index][2]
    mutated = json_mutation(raw, rng)
    doc[d_index] = (3, 2, mutated[1] if mutated else raw[:rng.randrange(len(raw) + 1)])
    row[r_index] = (1, 2, pb_join(doc))
    fields[index] = (2, 2, pb_join(row))
    return kind, pb_join(fields)


# ---------------------------------------------------------------------------
# Byte mutations
# ---------------------------------------------------------------------------

INTERESTING = b'"\\{}[],:0-e.n \x00\x1f\x7f\x80\xc3\xff'


def byte_mutation(data, rng):
    if not data:
        return "insert_byte", bytes([rng.choice(INTERESTING)])
    if rng.random() < 0.6:
        position = rng.randrange(len(data))
        replacement = rng.choice(INTERESTING) if rng.random() < 0.7 else rng.randrange(256)
        if replacement == data[position]:
            replacement ^= 0x01
        return "byte_flip", data[:position] + bytes([replacement]) + data[position + 1:]
    return "truncate", data[:rng.randrange(len(data))]


# ---------------------------------------------------------------------------
# Limit edges
# ---------------------------------------------------------------------------

def run_ref(func, args):
    return api.call(func, args)


def limit_edges(func, args, index, rng):
    """Cases at the smallest value of limit `index` that keeps the outcome."""
    kinds = api.FUNCTIONS[func][1]
    if "L" not in kinds:
        return []
    position = kinds.index("L")
    base = run_ref(func, args)
    original = args[position][index]

    def with_value(value):
        new = list(args)
        limits = list(new[position])
        limits[index] = value
        new[position] = limits
        return new

    lo, hi = 0, original
    if run_ref(func, with_value(lo)) == base:
        threshold = 0
    else:
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if run_ref(func, with_value(mid)) == base:
                hi = mid
            else:
                lo = mid
        threshold = hi
    out = []
    for value in sorted({max(0, threshold - 1), threshold, threshold + 1}):
        out.append(("limit_edge:%s=%d" % (LIMIT_NAMES[index], value), with_value(value)))
    return out


# ---------------------------------------------------------------------------
# Case generation
# ---------------------------------------------------------------------------

def mutate(vector_case, rng):
    """One mutation of a vector case: [(kind, func, args)]. A fifth of them
    mutate the input and then run limit edges of one limit on the result."""
    func, args = vector_case
    kinds = api.FUNCTIONS[func][1]
    byte_args = [i for i, k in enumerate(kinds) if k in ("b", "s", "so") and args[i] is not None]
    if not byte_args:
        if "L" in kinds:
            return [(kind, func, new) for kind, new in limit_edges(func, args, rng.randrange(9), rng)]
        return []
    if "L" in kinds and rng.random() < 0.2:
        first = mutate_bytes(func, args, kinds, byte_args, rng)
        kind, _, mutated = first[0]
        return [(kind + "+" + edge, func, new)
                for edge, new in limit_edges(func, mutated, rng.randrange(9), rng)]
    return mutate_bytes(func, args, kinds, byte_args, rng)


def mutate_bytes(func, args, kinds, byte_args, rng):
    reply = REPLY_ARG.get(func, 0)
    target = reply if reply in byte_args and rng.random() < 0.8 else rng.choice(byte_args)
    data = bytes(args[target])
    result = None
    if (func, target) in PROTOBUF_ARG and rng.random() < 0.7:
        result = protobuf_mutation(data, rng, func)
    elif kinds[target] == "b" and rng.random() < 0.7:
        result = json_mutation(data, rng)
    if result is None:
        result = byte_mutation(data, rng)
    kind, new_data = result
    new = list(args)
    new[target] = new_data
    return [("%s@%d" % (kind, target), func, new)]


def build_cases(count, seed):
    vectors = selftest.load_vectors()
    bases = []
    cases = []
    for vector in vectors:
        args = [selftest.decode_arg(a) for a in vector["args"]]
        bases.append((vector["func"], args))
        cases.append((vector["id"], "vector", vector["func"], args))
    # Every limit of every vector at its measured edge and one either side.
    for vector, (func, args) in zip(vectors, bases):
        if "L" not in api.FUNCTIONS[func][1]:
            continue
        seen = set()
        for index in range(9):
            for kind, new in limit_edges(func, args, index, None):
                key = request_line(func, new)
                if key in seen:
                    continue
                seen.add(key)
                cases.append(("e<%s" % vector["id"], kind, func, new))
    rng = random.Random(seed)
    produced = 0
    attempts = 0
    while produced < count and attempts < count * 20:
        attempts += 1
        index = rng.randrange(len(bases))
        for kind, func, args in mutate(bases[index], rng):
            if produced >= count:
                break
            produced += 1
            cases.append(("m%05d<%s" % (produced, vectors[index]["id"]), kind, func, args))
    return cases


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

class ProtocolError(Exception):
    pass


class Driver:
    def __init__(self, command):
        self.process = subprocess.Popen(shlex.split(command), stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, cwd=os.getcwd())

    def ask(self, line):
        try:
            self.process.stdin.write(line.encode("ascii") + b"\n")
            self.process.stdin.flush()
        except (BrokenPipeError, OSError) as error:
            raise ProtocolError("driver closed its input: %r" % (error,))
        answer = self.process.stdout.readline()
        if not answer.endswith(b"\n"):
            raise ProtocolError("driver ended without a response to: %s" % line[:200])
        try:
            return answer.decode("ascii").rstrip("\n")
        except UnicodeDecodeError:
            raise ProtocolError("non-ASCII response: %r" % answer[:200])

    def close(self):
        try:
            self.process.stdin.close()
        except OSError:
            pass
        try:
            self.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.process.terminate()   # the driver this harness started
            self.process.wait()


# Printable ASCII that idna's AsciiDenyList::URL lets through in a host and the `url`
# library's domain_ok does not (a double quote would end the JSON string first).
HOST_EXTRA = b"!$&'()*+,;=`{}~"
HOST = re.compile(b"(?<=https://)[A-Za-z0-9._" + re.escape(HOST_EXTRA) + b"-]+")


def strict_url(driver, func, args, reference, got):
    """The documented strict-url refusal, shown by its cause; see the module's text."""
    if func not in ("profile_load", "profile_binding"):
        return False
    if reference.split(" ")[1] != "ok" or got.split(" ")[1:2] != ["invalid"]:
        return False
    plain = HOST.sub(lambda m: bytes(97 if c in HOST_EXTRA else c for c in m.group()), args[0])
    if plain == args[0]:
        return False
    changed = [plain] + list(args[1:])
    expected = response_line(run_ref(func, changed), func)
    return expected.split(" ")[1] == "ok" and driver.ask(request_line(func, changed)) == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("driver", nargs="?")
    parser.add_argument("--cases", type=int, default=1000, help="seeded mutations after the vectors")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--reference-only", action="store_true")
    parser.add_argument("--max-print", type=int, default=200, help="disagreement lines to print")
    parser.add_argument("--funcs", default="", help="comma-separated functions to keep")
    options = parser.parse_args()
    if not options.reference_only and not options.driver:
        parser.error("give a DRIVER command or --reference-only")

    cases = build_cases(options.cases, options.seed)
    if options.funcs:
        keep = set(options.funcs.split(","))
        unknown = keep - set(api.FUNCTIONS)
        if unknown:
            parser.error("unknown functions: %s" % ", ".join(sorted(unknown)))
        cases = [c for c in cases if c[2] in keep]
    driver = None if options.reference_only else Driver(options.driver)
    agree = disagree = crashes = strict = 0
    by_func = Counter()
    by_kind = Counter()
    outcomes = Counter()
    diff_by_func = Counter()
    printed = 0
    try:
        for case_id, kind, func, args in cases:
            line = request_line(func, args)
            by_func[func] += 1
            by_kind[kind.split("@")[0].split(":")[0]] += 1
            try:
                reference = response_line(run_ref(func, args), func)
            except Exception as error:  # the reference must never crash
                crashes += 1
                print("CRASH %s %s | %s | %r" % (case_id, kind, line, error))
                continue
            outcomes[reference.split(" ")[1]] += 1
            if driver is None:
                continue
            got = driver.ask(line)
            if got == reference:
                agree += 1
            elif strict_url(driver, func, args, reference, got):
                strict += 1
                print("STRICT-URL %s %s | %s | ref: %s | got: %s" % (case_id, kind, line, reference, got))
            else:
                disagree += 1
                diff_by_func[func] += 1
                if printed < options.max_print:
                    printed += 1
                    print("DIFF %s %s | %s | ref: %s | got: %s" % (case_id, kind, line, reference, got))
    except ProtocolError as error:
        print("PROTOCOL %s" % error)
        driver.close()
        return 2
    if driver is not None:
        driver.close()

    print("summary: %d cases (%d vectors, %d limit edges of the vectors, %d seeded mutations), seed %d"
          % (len(cases), sum(1 for c in cases if c[1] == "vector"),
             sum(1 for c in cases if c[0].startswith("e<")),
             sum(1 for c in cases if c[0].startswith("m")), options.seed))
    print("  by function: " + ", ".join("%s=%d" % kv for kv in sorted(by_func.items())))
    print("  by kind: " + ", ".join("%s=%d" % kv for kv in sorted(by_kind.items())))
    print("  reference outcomes: " + ", ".join("%s=%d" % kv for kv in sorted(outcomes.items())))
    if crashes:
        print("  reference crashes: %d" % crashes)
    if driver is not None:
        print("  agree=%d documented(strict-url)=%d disagree=%d" % (agree, strict, disagree))
        if disagree:
            print("  disagreements by function: "
                  + ", ".join("%s=%d" % kv for kv in sorted(diff_by_func.items())))
    else:
        print("  reference only: no driver was run")
    return 1 if (disagree or crashes) else 0


if __name__ == "__main__":
    sys.exit(main())
