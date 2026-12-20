"""Compare the Makoto `kasumi_proto` library (checked native build) with protoc and
independent references, using the real Kasumi schema.

1. protoc --encode: random messages of every response type are written in text format,
   encoded by protoc with kasumi.proto, and decoded by the driver in both modes. The
   driver's views must match kref.py and carry the generated values; protoc's bytes must
   equal pbref's encoding of the same values.
2. Wire-level fuzzing: messages with unknown fields, repeated and wrongly typed fields,
   non-canonical varints, bad UTF-8, truncations and flipped bytes are decoded by the
   driver and by kref.py in both modes (exact match), and by protoc --decode as an
   acceptance oracle for prost mode (every acceptance must agree; refusals may differ
   only in the documented cases).
3. Encoders: driver output for every request shape is decoded by protoc --decode into
   the request message and must give back the inputs, byte for byte.
4. gRPC pieces: the snapshot JSON envelope, message frames, grpc-status parsing, the
   HTTP-status fallback, grpc-timeout values and bearer tokens against Python
   transcriptions of the Rust client and tonic.

Run from anywhere: python3.12 -B compare.py --kamotsu PATH [--quick] [--seed N]
"""
import argparse
import concurrent.futures
import random
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import kref  # noqa: E402
from kref import pbref  # noqa: E402

PROTO_DIR = Path("/Users/takemiyamakoto/soramitsudev/kasumi/crates/kasumi-client/proto")

# Field lists with presence: (number, key, kind, sub, explicit presence).
FIELDS = {
    "Document": [(1, "id", "string", None, False), (2, "version", "uint64", None, False),
                 (3, "body_json", "bytes", None, False)],
    "GetResponse": [(1, "document", "msg", "Document", True)],
    "QueryRow": [(1, "document", "msg", "Document", True), (2, "score", "float", None, True)],
    "QueryResponse": [(1, "revision", "uint64", None, False), (2, "rows", "rep_msg", "QueryRow", False),
                      (3, "aggregates_json", "rep_bytes", None, False), (4, "cursor", "string", None, True)],
    "VersionEntry": [(1, "target_path", "string", None, False), (2, "revision", "uint64", None, False)],
    "WriteReceipt": [(1, "revision", "uint64", None, False), (2, "contract", "string", None, False),
                     (3, "versions", "rep_msg", "VersionEntry", False)],
    "DatabaseError": [(1, "code", "string", None, False), (2, "message", "string", None, False)],
    "MutationReceiptScope": [(1, "tenant", "string", None, False), (2, "incarnation", "string", None, False),
                             (3, "principal", "string", None, False)],
    "ReceiptResponse": [(1, "committed", "oneof", "WriteReceipt", True), (2, "rejected", "oneof", "DatabaseError", True),
                        (3, "request_digest", "string", None, False), (4, "scope", "msg", "MutationReceiptScope", True)],
    "ReadSnapshotResponse": [(1, "response_json", "bytes", None, False)],
    "CollectionsResponse": [(1, "definitions_json", "rep_bytes", None, False)],
    "CloseSnapshotLeaseResponse": [],
}
# Driver op and kref message name for each proto message.
OPS = {"ReadSnapshotResponse": (1, "value"), "Document": (3, None), "GetResponse": (4, None), "QueryRow": (5, None),
       "QueryResponse": (6, None), "VersionEntry": (7, None), "WriteReceipt": (8, None), "DatabaseError": (9, None),
       "MutationReceiptScope": (10, None), "ReceiptResponse": (11, None), "CollectionsResponse": (12, None),
       "CloseSnapshotLeaseResponse": (13, None)}
# Other bytes-only responses the same reader serves, decoded through protoc as well.
BYTES_RESPONSES = ["ReadRestoreLineageResponse", "ReadChangeFeedResponse", "StagedTransactionStatusResponse",
                   "SnapshotLeaseResponse", "SnapshotScanPageResponse", "MutationCapacityResponse"]


def record(op, flag, payload):
    return bytes([op, flag]) + struct.pack(">I", len(payload)) + payload


def run_driver(binary, recs):
    data = b"".join(record(*r) for r in recs) + b"\x00"
    out = subprocess.run([binary], input=data, capture_output=True, check=True).stdout
    results, at = [], 0
    while at < len(out):
        status = out[at]
        n = struct.unpack(">I", out[at + 1:at + 5])[0]
        results.append((status, out[at + 5:at + 5 + n]))
        at += 5 + n
    if len(results) != len(recs):
        raise SystemExit(f"driver returned {len(results)} results for {len(recs)} records")
    return results


def protoc(mode, message, data):
    r = subprocess.run(["protoc", f"--{mode}=kasumi.v1.{message}", "-I", str(PROTO_DIR), "kasumi.proto"],
                       input=data, capture_output=True)
    return r.returncode == 0, r.stdout


def protoc_many(jobs):
    """Runs (mode, message, data) jobs concurrently; results in job order."""
    with concurrent.futures.ThreadPoolExecutor(max_workers=24) as pool:
        return list(pool.map(lambda j: protoc(*j), jobs))


# Text format ------------------------------------------------------------------------------

def escape(b):
    out = []
    for x in b:
        if 32 <= x < 127 and x not in (34, 39, 92):
            out.append(chr(x))
        else:
            out.append("\\%03o" % x)
    return '"' + "".join(out) + '"'


def unescape(s):
    out = bytearray()
    i = 0
    while i < len(s):
        c = s[i]
        if c != "\\":
            out += c.encode("utf-8")
            i += 1
            continue
        n = s[i + 1]
        if n in "01234567":
            j = i + 1
            while j < len(s) and j < i + 4 and s[j] in "01234567":
                j += 1
            out.append(int(s[i + 1:j], 8) & 0xFF)
            i = j
        elif n == "x":
            j = i + 2
            while j < len(s) and j < i + 4 and s[j] in "0123456789abcdefABCDEF":
                j += 1
            out.append(int(s[i + 2:j], 16))
            i = j
        else:
            out += {"n": b"\n", "r": b"\r", "t": b"\t", '"': b'"', "'": b"'", "\\": b"\\"}.get(n, n.encode())
            i += 2
    return bytes(out)


def parse_flat(text):
    """Top-level `key: value` pairs of a text-format message without nesting."""
    pairs = []
    for line in text.decode("utf-8").splitlines():
        key, _, value = line.partition(": ")
        value = value.strip()
        pairs.append((key.strip(), unescape(value[1:-1]) if value.startswith('"') else value))
    return pairs


def to_text(name, tree):
    parts = []
    for number, key, kind, sub, _ in FIELDS[name]:
        if key not in tree:
            continue
        v = tree[key]
        if kind in ("string", "bytes"):
            parts.append(f"{key}: {escape(v)}")
        elif kind == "uint64":
            parts.append(f"{key}: {v}")
        elif kind == "float":
            parts.append(f"{key}: {v!r}")
        elif kind in ("msg", "oneof"):
            parts.append(f"{key} {{ {to_text(sub, v)} }}")
        elif kind == "rep_msg":
            parts += [f"{key} {{ {to_text(sub, x)} }}" for x in v]
        else:
            parts += [f"{key}: {escape(x)}" for x in v]
    return " ".join(parts)


def encode_tree(name, tree):
    out = b""
    for number, key, kind, sub, explicit in FIELDS[name]:
        if key not in tree:
            continue
        v = tree[key]
        if kind in ("string", "bytes"):
            if v or explicit:
                out += pbref.len_field(number, v)
        elif kind == "uint64":
            if v:
                out += pbref.varint_field(number, v)
        elif kind == "float":
            out += pbref.fixed32_field(number, struct.unpack("<I", struct.pack("<f", v))[0])
        elif kind in ("msg", "oneof"):
            out += pbref.len_field(number, encode_tree(sub, v))
        elif kind == "rep_msg":
            out += b"".join(pbref.len_field(number, encode_tree(sub, x)) for x in v)
        else:
            out += b"".join(pbref.len_field(number, x) for x in v)
    return out


def rand_text(rng):
    alphabet = ["a", "Z", "0", "/", "~", " ", '"', "\\", "é", "€", "😀", "\n", "\x00"]
    return "".join(rng.choice(alphabet) for _ in range(rng.choice([0, 0, 1, 3, 12, 40]))).encode()


def rand_bytes(rng):
    return bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 0, 1, 7, 40, 200])))


def rand_tree(rng, name, depth=0):
    tree = {}
    oneof_done = False
    for number, key, kind, sub, explicit in FIELDS[name]:
        if rng.random() < 0.25:
            continue
        if kind == "string":
            tree[key] = rand_text(rng)
        elif kind == "bytes":
            tree[key] = rand_bytes(rng)
        elif kind == "uint64":
            tree[key] = rng.choice([0, 1, 127, 128, 2 ** 32, 2 ** 64 - 1, rng.getrandbits(rng.randint(1, 64))])
        elif kind == "float":
            tree[key] = rng.choice([0.0, 1.5, -2.25, 1e30, rng.randint(-1000, 1000) / 8])
        elif kind == "oneof":
            if not oneof_done and rng.random() < 0.6:
                tree[key] = rand_tree(rng, sub, depth + 1)
                oneof_done = True
        elif kind == "msg":
            tree[key] = rand_tree(rng, sub, depth + 1)
        elif kind == "rep_msg":
            tree[key] = [rand_tree(rng, sub, depth + 1) for _ in range(rng.choice([0, 1, 2, 5]))]
        else:
            tree[key] = [rand_bytes(rng) for _ in range(rng.choice([0, 1, 3]))]
    return tree


def matches(name, tree, d, buf):
    """The kref decode `d` of `buf` carries the values of `tree`."""
    for number, key, kind, sub, explicit in FIELDS[name]:
        got = d["value" if name == "ReadSnapshotResponse" else key]
        if kind in ("string", "bytes"):
            want = tree.get(key, b"")
            present = key in tree and (explicit or want != b"")
            if got[0] != present or buf[got[1]:got[2]] != want:
                return False
        elif kind == "uint64":
            if got[1] != tree.get(key, 0) or got[0] != (tree.get(key, 0) != 0):
                return False
        elif kind == "float":
            want = struct.unpack("<I", struct.pack("<f", tree[key]))[0] if key in tree else 0
            if got[0] != (key in tree) or got[1] != want:
                return False
        elif kind in ("msg", "oneof"):
            if got[0] != (key in tree):
                return False
            if key in tree and not matches(sub, tree[key], got[1], buf):
                return False
        elif kind == "rep_msg":
            want = tree.get(key, [])
            if len(got) != len(want) or not all(matches(sub, t, g, buf) for t, g in zip(want, got)):
                return False
        else:
            want = tree.get(key, [])
            if [buf[s:e] for s, e in got] != want:
                return False
    return True


def kref_name(message):
    return {"ReadSnapshotResponse": "BytesMessage", "CloseSnapshotLeaseResponse": "Empty"}.get(message, message)


# C++ protobuf reads keys and length prefixes as 32-bit varints and refuses one longer
# than five bytes (padded with redundant 0x80 groups); prost reads every varint up to ten
# bytes and only checks the value. This walks the message, and every nested message the
# C++ parser descends into, for such a prefix.

def varint_width(buf, pos, end):
    n = 0
    while pos + n < end and buf[pos + n] & 0x80:
        n += 1
    return n + 1


def long_prefix(name, buf, start, end):
    schema = kref.SCHEMA[name]
    pos = start
    while pos < end:
        kw = varint_width(buf, pos, end)
        if kw > 5:
            return True
        try:
            number, wt, _, fs, fe, nxt = pbref.read_field(buf, pos, end, False)
        except Exception:
            return False
        if wt == 2:
            if varint_width(buf, pos + kw, end) > 5:
                return True
            entry = schema.get(number)
            if entry and entry[0] in ("msg", "oneof", "rep_msg") and long_prefix(entry[1], buf, fs, fe):
                return True
        pos = nxt
    return False


# Wire-level fuzzing -----------------------------------------------------------------------

def pad_varint(enc, rng):
    if len(enc) >= 10:
        return enc
    extra = rng.randint(1, 10 - len(enc))
    return enc[:-1] + bytes([enc[-1] | 0x80]) + b"\x80" * (extra - 1) + b"\x00"


def rand_raw(rng, name, depth=0):
    fields = FIELDS[name]
    out = b""
    for _ in range(rng.randint(0, 6)):
        r = rng.random()
        if fields and r < 0.7:
            number, key, kind, sub, _ = rng.choice(fields)
            wt = {"string": 2, "bytes": 2, "uint64": 0, "float": 5, "msg": 2, "oneof": 2, "rep_msg": 2, "rep_bytes": 2}[kind]
            if rng.random() < 0.08:
                wt = rng.choice([0, 1, 2, 5])
        else:
            number = rng.choice([5, 6, 15, 16, 100, 2047, pbref.MAX_FIELD])
            sub = None
            kind = "unknown"
            wt = rng.choice([0, 1, 2, 5])
        key_bytes = pbref.key(number, wt)
        if rng.random() < 0.05:
            key_bytes = pad_varint(key_bytes, rng)
        if wt == 0:
            v = pbref.encode_varint(rng.choice([0, 1, 300, 2 ** 64 - 1, rng.getrandbits(40)]))
            if rng.random() < 0.1:
                v = pad_varint(v, rng)
            out += key_bytes + v
        elif wt == 1:
            out += key_bytes + bytes(rng.getrandbits(8) for _ in range(8))
        elif wt == 5:
            out += key_bytes + bytes(rng.getrandbits(8) for _ in range(4))
        else:
            if kind in ("msg", "oneof", "rep_msg") and depth < 3:
                payload = rand_raw(rng, sub, depth + 1)
            elif kind == "string" and rng.random() < 0.8:
                payload = rand_text(rng)
            else:
                payload = rand_bytes(rng)
            ln = pbref.encode_varint(len(payload))
            if rng.random() < 0.05:
                ln = pad_varint(ln, rng)
            out += key_bytes + ln + payload
    return out


def mutate(rng, data):
    b = bytearray(data)
    if not b:
        return bytes([rng.getrandbits(8)])
    op = rng.randint(0, 3)
    i = rng.randrange(len(b))
    if op == 0:
        b[i] = rng.getrandbits(8)
    elif op == 1:
        b[i] ^= 1 << rng.randrange(8)
    elif op == 2:
        del b[i:]
    else:
        b.insert(i, rng.getrandbits(8))
    return bytes(b)


# gRPC references --------------------------------------------------------------------------

def frame_ref(buf, start, maximum, unary):
    end = len(buf)
    if unary and start == end:
        return 26, b""
    if end - start < 5:
        return 21, b""
    if buf[start] == 1:
        return 22, b""
    if buf[start] != 0:
        return 23, b""
    n = struct.unpack(">I", buf[start + 1:start + 5])[0]
    if n > maximum:
        return 24, b""
    if n > end - start - 5:
        return 21, b""
    if unary and start + 5 + n != end:
        return 25, b""
    return 0, struct.pack(">II", start + 5, start + 5 + n)


def status_ref(b):
    """tonic `Code::from_bytes`."""
    if len(b) == 1 and 48 <= b[0] <= 57:
        return b[0] - 48
    if len(b) == 2 and b[0] == 49 and 48 <= b[1] <= 54:
        return 10 + b[1] - 48
    return 2


def http_ref(s):
    return {400: 13, 401: 16, 403: 7, 404: 12, 429: 14, 502: 14, 503: 14, 504: 14}.get(s, 2)


def timeout_ref(nanos):
    """tonic `duration_to_grpc_timeout` for `Duration::from_nanos(nanos)`."""
    secs = nanos // 10 ** 9
    for value, unit in ((nanos, "n"), (nanos // 1000, "u"), (nanos // 10 ** 6, "m"), (secs, "S"),
                        (secs // 60, "M"), (secs // 60 // 60, "H")):
        if value <= 99_999_999:
            return value, ord(unit)
    raise AssertionError


def bearer_ref(b):
    """`kasumi-client/src/lib.rs::authorized`."""
    return 1 <= len(b) <= 32768 and all(33 <= x <= 126 for x in b)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kamotsu", required=True, type=Path)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    scale = 1 if args.quick else 4

    subprocess.run([str(args.kamotsu), "build"], cwd=HERE, check=True, capture_output=True)
    binary = HERE / "target/debug/kasumi_proto_conformance"
    failures = 0
    totals = {}

    def tally(name, n, bad):
        nonlocal failures
        failures += bad
        prev = totals.get(name, (0, 0))
        totals[name] = (prev[0] + n, prev[1] + bad)

    def check(name, recs, expected):
        got = run_driver(binary, recs)
        bad = 0
        for r, g, e in zip(recs, got, expected):
            if g != e:
                bad += 1
                if bad <= 5:
                    print(f"MISMATCH {name}: op={r[0]} flag={r[1]} input={r[2][:48].hex()} got={g[0]},{g[1][:64].hex()} want={e[0]},{e[1][:64].hex()}")
        tally(name, len(recs), bad)
        return got

    # 1. protoc --encode of random messages of every response type.
    for message in FIELDS:
        op, _ = OPS[message]
        recs, exps = [], []
        bad = 0
        trees = [rand_tree(rng, message) for _ in range(12 * scale)]
        encoded = protoc_many([("encode", message, to_text(message, t).encode()) for t in trees])
        for tree, (ok, data) in zip(trees, encoded):
            if not ok:
                print("PROTOC --encode FAILED", message, to_text(message, tree)[:200])
                bad += 1
                continue
            if data != encode_tree(message, tree):
                print("PROTOC BYTES DIFFER FROM pbref", message, data[:48].hex(), encode_tree(message, tree)[:48].hex())
                bad += 1
            d = kref.decode(kref_name(message), data, 0, len(data), False)
            if not matches(message, tree, d, data):
                print("KREF VALUES DIFFER", message, data[:48].hex())
                bad += 1
            for strict in (0, 1):
                recs.append((op, strict, data))
                exps.append(kref.expected(op, data, strict == 1))
        tally(f"protoc --encode values {message}", len(recs) // 2, bad)
        check(f"decode protoc-encoded {message}", recs, exps)
    for message in BYTES_RESPONSES:
        recs, exps = [], []
        payloads = [rand_bytes(rng) for _ in range(4 * scale)]
        encoded = protoc_many([("encode", message, f"response_json: {escape(p)}".encode()) for p in payloads])
        for payload, (ok, data) in zip(payloads, encoded):
            if not ok:
                tally(f"protoc --encode {message}", 1, 1)
                continue
            for strict in (0, 1):
                recs.append((1, strict, data))
                exps.append(kref.expected(1, data, strict == 1))
        check(f"decode protoc-encoded {message}", recs, exps)

    # 2. Wire-level fuzzing in both modes, with protoc as the acceptance oracle.
    expected_refusals = {}
    for message in FIELDS:
        op, _ = OPS[message]
        inputs = []
        for _ in range(40 * scale):
            raw = rand_raw(rng, message)
            inputs.append(raw)
            inputs.append(mutate(rng, raw))
        recs = [(op, strict, c) for c in inputs for strict in (0, 1)]
        got = check(f"fuzz {message}", recs, [kref.expected(op, c, s == 1) for op, s, c in recs])
        oracle_n = oracle_bad = 0
        sample = inputs[: (len(inputs) if not args.quick else 40)]
        prost_mode = {c: g for (o, s, c), g in zip(recs, got) if s == 0}
        decoded = protoc_many([("decode", message, c) for c in sample])
        for c, (ok, _) in zip(sample, decoded):
            status = prost_mode[c][0]
            oracle_n += 1
            if status == 0 and not ok:
                if long_prefix(kref_name(message), c, 0, len(c)):
                    expected_refusals["C++ refuses a key or length prefix over 5 bytes"] = \
                        expected_refusals.get("C++ refuses a key or length prefix over 5 bytes", 0) + 1
                else:
                    oracle_bad += 1
                    print("PROTOC REFUSES WHAT THE DRIVER ACCEPTS", message, c.hex())
            elif status != 0 and ok:
                kind = kref.ERRORS[status - 1] if status <= 12 else str(status)
                # Documented differences from C++ protobuf: prost refuses a declared field
                # with the wrong wire type (C++ keeps it as unknown), a tenth varint byte
                # above 1 (C++ truncates) and a key above u32::MAX (C++ reads keys as
                # 32-bit varints and drops the high bits of a fifth byte); this library
                # refuses a second singular message or oneof member (both merge).
                if kind in ("WireType", "VarintOverflow", "InvalidKey", "Duplicate"):
                    expected_refusals[kind] = expected_refusals.get(kind, 0) + 1
                else:
                    oracle_bad += 1
                    print("PROTOC ACCEPTS WHAT THE DRIVER REFUSES", message, kind, c[:48].hex())
        tally(f"protoc --decode acceptance {message}", oracle_n, oracle_bad)

    # 3. Encoders, decoded by protoc into the request messages.
    enc_bad = enc_n = 0
    payloads = [b"", b"{}", b"\x00\xff"] + [rand_bytes(rng) for _ in range(20 * scale)] + [bytes(range(256)) * 600]
    got = run_driver(binary, [(20, 0, p) for p in payloads])
    request_kinds = (("ReadSnapshotRequest", "request_json"), ("MutateRequest", "batch_json"),
                     ("QueryRequest", "query_json"), ("MutationCapacityRequest", "request_json"),
                     ("StagedTransactionReference", "request_json"), ("BeginStagedTransactionRequest", "request_json"),
                     ("AppendStagedChunkRequest", "request_json"), ("OpenSnapshotLeaseRequest", "request_json"),
                     ("ReadSnapshotPageRequest", "request_json"), ("ScanSnapshotPageRequest", "request_json"),
                     ("StopStagedTransactionRequest", "request_json"), ("ReadRestoreLineageRequest", "request_json"),
                     ("ReadChangeFeedRequest", "request_json"))
    jobs, want_pairs = [], []
    for i, (p, (status, out)) in enumerate(zip(payloads, got)):
        enc_n += 1
        want = pbref.len_field(1, p) if p else b""
        if status != 0 or out != want:
            enc_bad += 1
            print("BYTES REQUEST DIFFERS", status, p[:32].hex())
            continue
        message, key = request_kinds[i % len(request_kinds)]
        jobs.append(("decode", message, out))
        want_pairs.append(([(key, p)] if p else [], message))
    for (ok, text), (wp, message) in zip(protoc_many(jobs), want_pairs):
        enc_n += 1
        if not ok or parse_flat(text) != wp:
            enc_bad += 1
            print("PROTOC DECODES BYTES REQUEST DIFFERENTLY", message)
    texts = [b"", b"a", "é€😀".encode(), b"tenant/one", rand_text(rng) * 50]
    pairs = [(a, b) for a in texts for b in texts] + [(rand_text(rng), rand_text(rng)) for _ in range(10 * scale)]
    got = run_driver(binary, [(21, 0, struct.pack(">I", len(a)) + a + b) for a, b in pairs])
    pair_kinds = (("GetRequest", "collection", "id"), ("AuthorityReceiptRequest", "tenant", "command_id"),
                  ("ControlChangeReference", "command_id", "authority_partition"))
    jobs, want_pairs = [], []
    for i, ((a, b), (status, out)) in enumerate(zip(pairs, got)):
        enc_n += 1
        want = (pbref.len_field(1, a) if a else b"") + (pbref.len_field(2, b) if b else b"")
        if status != 0 or out != want:
            enc_bad += 1
            print("STRING PAIR DIFFERS", status, a[:16], b[:16])
            continue
        message, k1, k2 = pair_kinds[i % 3]
        jobs.append(("decode", message, out))
        want_pairs.append((([(k1, a)] if a else []) + ([(k2, b)] if b else []), message))
    got = run_driver(binary, [(20, 0, t) for t in texts] + [(22, 0, b""), (22, 1, b"")])
    for i, (t, (status, out)) in enumerate(zip(texts, got)):
        message, key = (("ReceiptRequest", "idempotency_key"), ("SnapshotLeaseReference", "lease_id"))[i % 2]
        if status != 0:
            enc_bad += 1
        jobs.append(("decode", message, out))
        want_pairs.append(([(key, t)] if t else [], message))
    for value, (status, out) in zip((False, True), got[len(texts):]):
        if status != 0 or out != (b"\x08\x01" if value else b""):
            enc_bad += 1
            print("BOOL REQUEST DIFFERS", value, out.hex())
        jobs.append(("decode", "SetSuspendedRequest", out))
        want_pairs.append(([("suspended", "true")] if value else [], "SetSuspendedRequest"))
    for (ok, text), (wp, message) in zip(protoc_many(jobs), want_pairs):
        enc_n += 1
        if not ok or parse_flat(text) != wp:
            enc_bad += 1
            print("PROTOC DECODES REQUEST DIFFERENTLY", message, wp[:1])
    ok, empty = protoc("encode", "CollectionsRequest", b"")
    enc_n += 1
    if not ok or empty != b"":
        enc_bad += 1
    tally("encoders through protoc --decode", enc_n, enc_bad)

    # 4. Envelope, frames, status codes, timeouts and bearer tokens.
    env = []
    for _ in range(150 * scale):
        payload = rand_bytes(rng)
        body = b"\x0a" + pbref.encode_varint(len(payload)) + payload
        choice = rng.random()
        if choice < 0.2:
            body = mutate(rng, body)
        elif choice < 0.3:
            body = b"\x0a" + pad_varint(pbref.encode_varint(len(payload)), rng) + payload
        elif choice < 0.35:
            body = body + b"\x00"
        maximum = rng.choice([0, 16, 64, 1 << 20])
        env.append(struct.pack(">I", maximum) + body)
    for b in (b"", b"\x12\x00", b"\x0a", b"\x0a\x80", b"\x0a\x00", b"\x0a\xff\xff\xff\xff\xff\xff\xff\xff\xff\x01"):
        env.append(struct.pack(">I", 16) + b)
    check("json envelope", [(2, 0, e) for e in env],
          [kref.envelope(e, 4, len(e), struct.unpack(">I", e[:4])[0]) for e in env])

    frames = []
    for _ in range(150 * scale):
        msg = rand_bytes(rng)
        body = bytes([rng.choice([0, 0, 0, 1, 2, 255])]) + struct.pack(">I", len(msg)) + msg
        r = rng.random()
        if r < 0.2:
            body = body[:rng.randint(0, len(body))]
        elif r < 0.3:
            body = body + rand_bytes(rng)
        frames.append(struct.pack(">I", rng.choice([0, 16, 64, 1 << 24])) + body)
    frames += [struct.pack(">I", 16), struct.pack(">I", 16) + b"\x00\x00\x00\x00\x00",
               struct.pack(">I", 2 ** 32 - 1) + b"\x00\xff\xff\xff\xff"]
    for op, unary in ((30, False), (31, True)):
        check("frame" if op == 30 else "unary frame", [(op, 0, f) for f in frames],
              [frame_ref(f, 4, struct.unpack(">I", f[:4])[0], unary) for f in frames])
    lens = [0, 1, 255, 256, 65535, 65536, 2 ** 24, 2 ** 32 - 1] + [rng.getrandbits(32) for _ in range(50)]
    check("frame header", [(32, 0, struct.pack(">I", n)) for n in lens], [(0, b"\x00" + struct.pack(">I", n)) for n in lens])

    statuses = [str(i).encode() for i in range(0, 20)] + [b"", b"00", b"010", b" 1", b"1 ", b"-1", b"+1", b"a", b"17", b"16", b"99"]
    statuses += [bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 3))) for _ in range(200 * scale)]
    check("grpc-status", [(33, 0, s) for s in statuses], [(0, bytes([status_ref(s)])) for s in statuses])
    https = [0, 100, 200, 204, 400, 401, 403, 404, 408, 429, 500, 502, 503, 504, 505, 65535] + [rng.randint(0, 65535) for _ in range(100)]
    check("http status fallback", [(34, 0, struct.pack(">H", s)) for s in https], [(0, bytes([http_ref(s)])) for s in https])
    nanos = [0, 1, 99_999_999, 100_000_000, 99_999_999_999, 100_000_000_000, 99_999_999_999_999, 100_000_000_000_000,
             99_999_999 * 10 ** 9, 100_000_000 * 10 ** 9, 2 ** 64 - 1, 5 * 10 ** 9, 20 * 10 ** 9]
    nanos += [rng.getrandbits(rng.randint(1, 64)) for _ in range(300 * scale)]
    check("grpc-timeout", [(35, 0, struct.pack(">Q", n)) for n in nanos],
          [(0, struct.pack(">IB", *timeout_ref(n))) for n in nanos])
    tokens = [b"", b"a", b"a b", b"\x7f", b"~" * 32768, b"~" * 32769, b"tok\x00", "é".encode()]
    tokens += [bytes(rng.choice([rng.randint(33, 126), rng.getrandbits(8)]) for _ in range(rng.randint(0, 40))) for _ in range(200 * scale)]
    check("bearer token", [(36, 0, t) for t in tokens], [(0, bytes([1 if bearer_ref(t) else 0])) for t in tokens])
    codes = list(range(0, 40)) + [2 ** 32 - 1]
    check("code_from_u32", [(37, 0, struct.pack(">I", c)) for c in codes], [(0, bytes([c if c <= 16 else 2])) for c in codes])

    for name, (n, bad) in totals.items():
        print(f"{name}: {n} cases, {bad} mismatches")
    if expected_refusals:
        print("documented differences from C++ protobuf:", expected_refusals)
    print("FAIL" if failures else "PASS", f"({failures} failures)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
