"""Compare a Makoto RS16 --library-json artifact against Rust vectors and a Python encoder."""
import argparse
from collections import Counter
import ctypes as ct
from functools import cache
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


VECTOR_SHA256 = "f6122cd1ead8aa1829b52e5393bb1911fcd3943dfb437c3c6ad12e9fa2f0ae91"
MAX = (1 << 64) - 1
COUNTS = Counter()


def expect(label, got, wanted, case):
    if got != wanted:
        if isinstance(wanted, (bytes, bytearray)):
            at = next((i for i, (x, y) in enumerate(zip(got, wanted)) if x != y), min(len(got), len(wanted)))
            raise ValueError(f"{label} mismatch at byte {at} in {case}")
        raise ValueError(f"{label} mismatch in {case}, expected {wanted!r}, got {got!r}")
    COUNTS[label] += 1


def geometry(payload, k, m, row):
    if not payload or not k or not m or k + m > 65535 or not row or row % 2 or k * row > MAX:
        return None
    stripes = (payload + k * row - 1) // (k * row)
    remaining = payload - (stripes - 1) * k * row
    last = 2 * ((remaining + 2 * k - 1) // (2 * k))
    encoded = (k + m) * ((stripes - 1) * row + last)
    if encoded <= MAX:
        return payload, k, m, row, stripes, last, stripes * (k + m), encoded
    return None


# Polynomial basis over GF(2^16). Build logarithms once and invert the
# systematic Vandermonde matrix by elimination, independently of Lagrange
# interpolation and the nibble lookup tables used by the implementation.
def field():
    powers = [1]
    for _ in range(65534):
        x = powers[-1] << 1
        powers.append(x ^ 0x1100B if x >= 65536 else x)
    if len(set(powers)) != 65535 or 0 in powers:
        raise ValueError("Expected a generator of the nonzero field elements")
    logs = [0] * 65536
    for i, x in enumerate(powers):
        logs[x] = i
    return powers * 2, logs


EXP, LOG = field()


def mul(a, b):
    return EXP[LOG[a] + LOG[b]] if a and b else 0


@cache
def parity_matrix(k, m):
    v = [[EXP[i * j] for j in range(k)] for i in range(k + m)]
    rows = [v[i] + [int(j == i) for j in range(k)] for i in range(k)]
    for col in range(k):
        pivot = next(i for i in range(col, k) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        inverse = EXP[65535 - LOG[rows[col][col]]]
        rows[col] = [mul(x, inverse) for x in rows[col]]
        for i in range(k):
            if i != col:
                rows[i] = [a ^ mul(rows[i][col], b) for a, b in zip(rows[i], rows[col])]
    inverse_rows = [row[k:] for row in rows]
    return [combine(row, inverse_rows) for row in v[k:]]


def combine(coefficients, rows):
    result = [0] * len(rows[0])
    for coeff, row in zip(coefficients, rows, strict=True):
        for i, x in enumerate(row):
            result[i] ^= mul(coeff, x)
    return result


def encode(data, k, m, width):
    fmt = f"<{width // 2}H"
    padded = data.ljust(k * width, b"\0")
    rows = list(struct.iter_unpack(fmt, padded))
    return padded + b"".join(struct.pack(fmt, *combine(row, rows)) for row in parity_matrix(k, m))


def pinned(path):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != VECTOR_SHA256:
        raise ValueError("Expected the pinned conformance/rs16_vectors.txt")
    for line in data.decode("ascii").splitlines():
        length, k, m, row, expected = line.split()
        args = tuple(map(int, (length, k, m, row)))
        shape = geometry(*args)
        length, k, m, row, stripes, last, _, _ = shape
        payload = bytes((19 + i * 73) % 256 for i in range(length))
        widths = [row] * (stripes - 1) + [last]
        chunks = [encode(payload[i * k * row:(i + 1) * k * row], k, m, w) for i, w in enumerate(widths)]
        expect("Rust vectors", b"".join(chunks), bytes.fromhex(expected), args)
        yield shape, payload, chunks


# The adapter passes all slices and large optional plans through the generated
# C header. Python only exchanges integer lengths, masks and primitive arrays.
ADAPTER = r'''
#include "module.h"
typedef PREFIXslice_uint8_t Bytes;
typedef PREFIXslice_uint16_t Words;
static Opt_systematic systematic;
static Opt_recovery recovery;

static Opt_shape unpack(const uint64_t *x) {
    Opt_shape s = {.tag = 1, .value = {x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]}};
    return s;
}

int probe_shape(uint64_t *x) {
    Opt_shape s = PREFIX4rs16_shape(x[0], x[1], x[2], x[3]);
    if (s.tag == 1) {
        x[0] = s.value.f0; x[1] = s.value.f1; x[2] = s.value.f2; x[3] = s.value.f3;
        x[4] = s.value.f4; x[5] = s.value.f5; x[6] = s.value.f6; x[7] = s.value.f7;
    }
    return s.tag;
}

int probe_range(const uint64_t *x, uint64_t index, uint64_t *out) {
    Opt_shape s = unpack(x);
    Opt_chunk_range r = PREFIX4rs16_chunk_range(&s.value, index);
    if (r.tag == 1) { out[0] = r.value.f0; out[1] = r.value.f1; }
    return r.tag;
}

int probe_systematic(uint64_t k, uint64_t m) {
    systematic = PREFIX4rs16_systematic(k, m);
    return systematic.tag;
}

int probe_recovery(uint64_t k, uint64_t m, uint32_t mask) {
    recovery = PREFIX4rs16_recovery(k, m, mask);
    return recovery.tag;
}

int probe_columns(int recover, uint8_t *data, uint64_t size, uint64_t width) {
    Bytes columns = {data, size};
    if (recover) return PREFIX4rs16_recover_columns(&recovery.value, &columns, width);
    return PREFIX4rs16_check_columns(&systematic.value, &columns, width);
}

int probe_reconstruct(const uint64_t *x, uint8_t *word, uint64_t n, uint8_t *flags, uint64_t f,
                      uint8_t *payload, uint64_t len, uint16_t *scratch, uint64_t cap) {
    Opt_shape s = unpack(x);
    Bytes codeword = {word, n}, present = {flags, f}, output = {payload, len};
    Words workspace = {scratch, cap};
    return PREFIX4rs16_reconstruct(&s.value, &codeword, &present, &output, &workspace);
}
'''


def compile_module(module, cc, directory):
    pair = json.loads(module.read_bytes())
    header = pair["header"]
    (prefix,) = re.findall(r"\b(makoto_\w+_)4rs16_shape\(", header)
    adapter = ADAPTER.replace("PREFIX", prefix)
    for method in ("shape", "chunk_range", "systematic", "recovery"):
        (typ,) = re.findall(rf"\b(\w+)\s+{prefix}4rs16_{method}\(", header)
        adapter = adapter.replace("Opt_" + method, typ)
    (directory / "module.h").write_text(header)
    (directory / "module.c").write_text(pair["source"])
    (directory / "adapter.c").write_text(adapter)
    lib = directory / ("rs16.dll" if os.name == "nt" else "rs16.so")
    link = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run([cc, "-std=c11", "-O2", "-fPIC", link, "module.c", "adapter.c", "-o", lib],
                   cwd=directory, check=True)
    dll = ct.CDLL(str(lib))
    u64, u32 = ct.c_uint64, ct.c_uint32
    data = ct.POINTER(ct.c_uint8)
    shape = ct.POINTER(u64)
    dll.probe_shape.argtypes = [shape]
    dll.probe_range.argtypes = [shape, u64, shape]
    dll.probe_systematic.argtypes = [u64, u64]
    dll.probe_recovery.argtypes = [u64, u64, u32]
    dll.probe_columns.argtypes = [ct.c_int, data, u64, u64]
    dll.probe_reconstruct.argtypes = [shape, data, u64, data, u64, data, u64, ct.POINTER(ct.c_uint16), u64]
    return dll


Shape = ct.c_uint64 * 8


def shape_tests(dll):
    sizes = (0, 1, 2, 3, 4, 65534, 2**32 - 2, 2**32, 2**32 + 2, 2**63, MAX - 1, MAX)
    dims = [(0, 1), (1, 0), (1, 1), (2, 2), (3, 2), (4, 2), (16, 16),
            (1, 65534), (65534, 1), (65535, 1), (65534, 2), (MAX, 1), (1, MAX),
            (2**32 + 1, 1), (1, 2**32 + 1), (2**32 + 1, 2**32 + 1)]
    cases = set(product(sizes, dims, sizes))
    # Work in Python integers until we have checked the API argument range.
    # Probe both sides of the largest legal stripe and encoded byte counts.
    for k, m in dims:
        if not (k and m and k + m <= 65535):
            continue
        limit = (MAX // (2 * (k + m))) * (2 * k)
        widths = {2, 262144, 2**32 - 2, 2**32, 2**32 + 2, MAX - 1}
        for divisor in (k, k + m):
            top = (MAX // divisor) & ~1
            widths.update((top - 2, top, top + 2))
        for width in widths:
            if width <= MAX:
                for center in (1, k * width, k * width * 2, limit, MAX):
                    for delta in (-1, 0, 1):
                        if 0 <= center + delta <= MAX:
                            cases.add((center + delta, (k, m), width))
    for length, (k, m), width in sorted(cases):
        args = length, k, m, width
        s = geometry(*args)
        got = Shape(*args)
        expect("shape status", dll.probe_shape(got), int(s is not None), args)
        if s is None:
            if k > 2**32 and width > 2**32 and width % 2 == 0:
                COUNTS["rejected large factors"] += 1
            continue
        if s[-1] > MAX - 2 * 65535:
            COUNTS["near-limit encodings"] += 1
        expect("shape values", tuple(got), s, args)
        n = k + m
        _, _, _, _, stripes, last, chunks, _ = s
        indices = {0, n - 1, n, chunks // 2, chunks - n, chunks - 1, chunks, 2**32 + 1, MAX}
        if chunks <= 64:
            indices.update(range(chunks))
        bounds = (ct.c_uint64 * 2)()
        for index in sorted(indices):
            expect("range status", dll.probe_range(got, index, bounds), int(index < chunks), (s, index))
            if index < chunks:
                stripe, slot = divmod(index, n)
                size = last if stripe + 1 == stripes else width
                start = stripe * n * width + slot * size
                expect("range values", tuple(bounds), (start, start + size), (s, index))
        for field in (4, 5, 6, 7):
            changed = Shape(*s)
            changed[field] ^= 1
            expect("invalid shape", dll.probe_range(changed, 0, bounds), 0, (s, field))


GUARD = b"\x8b\x95\xf2\x14"


def view(data):
    return (ct.c_uint8 * len(data)).from_buffer(data)


def columns(dll, data, width, recover, expected, case, short=False, extra=False):
    buf = bytearray(data) + GUARD
    length = len(buf) if extra else len(data) - int(short)
    status = dll.probe_columns(recover, view(buf), length, width)
    expect("recover" if recover else "check", status, int(expected is not None), case)
    end = min(length, len(data))
    expect("column tail", buf[end:], data[end:] + GUARD, case)
    if expected is not None or not recover:
        expect("column bytes", buf[:len(data)], expected if recover else data, case)


def rebuild(dll, s, data, flags, expected, case, short=None, extra=False):
    word = bytearray(data) + GUARD
    received = bytearray(flags) + GUARD
    payload = bytearray([0xA5]) * s[0] + GUARD
    work = (ct.c_uint16 * (4 * s[1] + 1))()
    work[-1] = 0xAA55
    lengths = [len(data), len(flags), s[0], len(work) - 1]
    if short is not None:
        lengths[short] -= 1
    if extra:
        lengths = [len(word), len(received), len(payload), len(work)]
    ends = min(len(data), lengths[0]), min(s[0], lengths[2]), min(len(work) - 1, lengths[3])
    tails = word[ends[0]:], payload[ends[1]:], work[ends[2]:]
    status = dll.probe_reconstruct(Shape(*s), view(word), lengths[0], view(received), lengths[1],
                                   view(payload), lengths[2], work, lengths[3])
    expect("reconstruct", status, int(expected is not None), case)
    expect("received flags", received, flags + GUARD, case)
    expect("word tail", word[ends[0]:], tails[0], case)
    expect("payload tail", payload[ends[1]:], tails[1], case)
    expect("workspace tail", work[ends[2]:], tails[2], case)
    if expected is not None:
        expect("payload", payload[:s[0]], expected[0], case)
        expect("codeword", word[:len(data)], expected[1], case)


def masks(n):
    if n < 32:
        return range(1 << n)
    return (0, 0x7FFF, 0xFFFE0000, 0xFFFF, 0xFFFF0000, 0x80007FFF,
            0xAAAAAAAA, 0x55555555, 0x0F0F0F0F, 0xFFFFFFFF)


def plan_tests(dll):
    # Check both ends of the source index range for every supported layout.
    # Two field symbols per row let us compare the plan against the independent
    # Vandermonde encoder without inspecting any private table representation.
    width = 4
    for k, m in product(range(1, 17), repeat=2):
        n = k + m
        payload = bytes((17 * k + 29 * m + 73 * i) % 256 for i in range(k * width))
        stripe = encode(payload, k, m, width)
        expect("systematic dimensions", dll.probe_systematic(k, m), 1, (k, m))
        columns(dll, stripe, width, False, stripe, (k, m))
        first = (1 << k) - 1
        last = first << m
        masks = [first, last, (1 << n) - 1, last & (last - 1)]
        if n < 32:
            masks.append(first | (1 << n))
        for mask in masks:
            case = k, m, hex(mask)
            valid = mask.bit_length() <= n and mask.bit_count() >= k
            expect("recovery masks", dll.probe_recovery(k, m, mask), int(valid), case)
            if valid:
                data = bytearray(stripe)
                for row in range(n):
                    if not mask & (1 << row):
                        start = row * width
                        data[start:start + width] = b"\xed" * width
                columns(dll, data, width, True, stripe, case)


def exercise(dll, k, m, stripes, compact=None):
    n = k + m
    expect("systematic", dll.probe_systematic(k, m), 1, (k, m))
    if n < 32:
        expect("excess mask", dll.probe_recovery(k, m, (1 << (n + 1)) - 1), 0, (k, m))
    for stripe in stripes:
        width = len(stripe) // n
        case = k, m, width
        columns(dll, stripe, width, False, stripe, case)
        damaged = bytearray(stripe)
        damaged[-1] ^= 1
        columns(dll, damaged, width, False, None, case)
        expect("all rows", dll.probe_recovery(k, m, (1 << n) - 1), 1, case)
        for recover in (False, True):
            for invalid in (0, width - 1, MAX - 1):
                columns(dll, stripe, invalid, recover, None, (case, invalid))
            columns(dll, stripe, width, recover, None, (case, "short"), short=True)
            columns(dll, stripe, width, recover, stripe, (case, "extra"), extra=True)
    for mask in masks(n):
        flags, word = bytearray(), bytearray()
        enough = mask.bit_count() >= k
        for i, stripe in enumerate(stripes):
            width = len(stripe) // n
            # Rotate the available set independently in each compact stripe.
            keep = [(mask >> ((r + i) % n)) & 1 for r in range(n)]
            available = sum(bit << r for r, bit in enumerate(keep))
            case = k, m, width, i, hex(available)
            flags.extend(keep)
            data = bytearray(stripe)
            for row, present in enumerate(keep):
                if not present:
                    data[row * width:(row + 1) * width] = b"\xef" * width
            word.extend(data)
            expect("recovery plan", dll.probe_recovery(k, m, available), int(enough), case)
            if enough:
                columns(dll, data, width, True, stripe, case)
                # Flip each surplus row at the first and last bytes in turn.
                for row in [r for r, present in enumerate(keep) if present][k:]:
                    for offset in (row * width, (row + 1) * width - 1):
                        data[offset] ^= 1
                        columns(dll, data, width, True, None, (case, offset))
                        data[offset] ^= 1
                        COUNTS["corrupt surplus"] += 1
        if compact:
            s, payload = compact
            expected = (payload, b"".join(stripes)) if enough else None
            rebuild(dll, s, word, flags, expected, (s, hex(mask)))
        COUNTS["compact masks" if compact else "wide masks"] += 1


def run(dll, vectors):
    shape_tests(dll)
    plan_tests(dll)
    for k, m in ((0, 1), (1, 0), (17, 1), (1, 17), (MAX, MAX)):
        expect("invalid systematic", dll.probe_systematic(k, m), 0, (k, m))
        expect("invalid recovery", dll.probe_recovery(k, m, 0xFFFFFFFF), 0, (k, m))
    for s, payload, stripes in vectors:
        _, k, m, _, _, _, count, _ = s
        exercise(dll, k, m, stripes, (s, payload))
        flags = bytes([1]) * count
        full = b"".join(stripes)
        rebuild(dll, s, full, flags, (payload, full), (s, "extra"), extra=True)
        for short in range(4):
            rebuild(dll, s, full, flags, None, (s, "short", short), short)
        rebuild(dll, s, full, flags[:-1] + b"\x02", None, (s, "flag"))
        damaged = bytearray(full)
        damaged[-1] ^= 1
        rebuild(dll, s, damaged, flags, None, (s, "parity"))
    # Keep parity consistent while violating the terminal zero-padding rule.
    padded = encode(b"\x13\x01", 1, 1, 2)
    expect("padding plan", dll.probe_systematic(1, 1), 1, "padding")
    columns(dll, padded, 2, False, padded, "valid parity despite padding")
    rebuild(dll, geometry(1, 1, 1, 4), padded, b"\x01\x01", None, "padding")
    maximum = 262144
    payload = bytes((19 + 73 * i + i // 4093) % 256 for i in range(4 * maximum))
    wide = encode(payload, 4, 2, maximum)
    for width in (2, 8190, 8192, 8194, maximum):
        window = b"".join(wide[i:i + width] for i in range(0, len(wide), maximum))
        exercise(dll, 4, 2, [window])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", required=True, type=Path, help="JSON produced by makotoc emit-c --library-json")
    parser.add_argument("--vectors", required=True, type=Path, help="Pinned conformance/rs16_vectors.txt")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    options = parser.parse_args()
    vectors = list(pinned(options.vectors))
    with tempfile.TemporaryDirectory(prefix="rs16-") as tmp:
        dll = compile_module(options.module, options.cc, Path(tmp).resolve())
        run(dll, vectors)
    for label, expected in {"Rust vectors": 5, "shape status": 3053, "range status": 9478,
                            "systematic dimensions": 256, "recovery masks": 1279,
                            "compact masks": 190, "wide masks": 320, "corrupt surplus": 364}.items():
        if COUNTS[label] != expected:
            raise ValueError(f"Expected {expected} checks of {label}, ran {COUNTS[label]}")
    print(json.dumps(dict(COUNTS), sort_keys=True))


if __name__ == "__main__":
    main()
