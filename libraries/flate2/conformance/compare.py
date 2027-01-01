"""Native conformance run for flate2 against Python 3.12 zlib and gzip.

1. Makoto gzip and raw DEFLATE of empty, random, repetitive and text inputs up to 8 MiB,
   at every chain setting, decompress in Python to the original bytes and stay within the
   proved bound (65535 * len <= 65542 * n + 524280, plus 18 bytes for gzip).
2. Python output at every level 0..9, every strategy, several memory levels and window
   sizes, with sync and full flushes, and gzip headers carrying FEXTRA, FNAME, FCOMMENT and
   FHCRC, inflates in Makoto to the original bytes.
3. Malformed streams are refused: hand-made defects of every kind, truncation at every
   offset, single-bit corruption at every offset of small members, and outputs above the
   caller's limit (including a 64 MiB decompression bomb against a 1 MiB limit). Streams
   of more than 1024 bytes, whole, cut short and with flipped bits, get Python's verdict,
   bytes and end of stream. So does a stream of many short blocks of every kind.
4. A stream of empty blocks takes at most 10 times as long as one of the same size with
   long blocks.
5. Compression ratio and throughput next to zlib levels 1 and 6.

Run: python3.12 -B compare.py --kamotsu PATH [--quick] [--seed S]
"""
import argparse
import gzip
import json
import random
import resource
import struct
import subprocess
import sys
import sysconfig
import time
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINARY = HERE / "target/debug/flate2_driver"
E_ARGS, E_FORMAT, E_LIMIT, E_TRUNCATED, E_CHECKSUM, E_SPACE, E_HEADER = -6001, -6002, -6003, -6004, -6005, -6006, -6007
REFUSALS = {E_FORMAT, E_LIMIT, E_TRUNCATED, E_CHECKSUM, E_HEADER}
CHAINS = (0, 8, 128)
CHECKS = {}


def check(name, ok, detail=""):
    CHECKS[name] = CHECKS.get(name, 0) + 1
    if not ok:
        raise SystemExit(f"FAILED: {name} {detail}")


def records(out):
    got, at = [], 0
    while at + 16 <= len(out):
        status, n = struct.unpack(">qQ", out[at:at + 16])
        got.append((status, out[at + 16:at + 16 + n]))
        at += 16 + n
    if at != len(out):
        raise SystemExit(f"driver output has {len(out) - at} trailing bytes")
    return got


def drive(*args, data=b""):
    r = subprocess.run([str(BINARY), *map(str, args)], input=data, capture_output=True, timeout=900)
    if r.returncode not in (0, 1):
        raise SystemExit(f"driver exited {r.returncode}: {r.stderr[-400:]!r}")
    return records(r.stdout)


def within_bound(n, m, framing=0):
    return 65535 * (m - framing) <= 65542 * n + 524280


def corpus_text(limit):
    root = Path(sysconfig.get_paths()["stdlib"])
    out = bytearray()
    for p in sorted(root.glob("*.py")):
        out += p.read_bytes()
        if len(out) >= limit:
            break
    return bytes(out[:limit])


def fee_status_json(rng, entries):
    rows = []
    for i in range(entries):
        rows.append({"projection": f"fee-policy-{i:04d}", "asset": "NZD#niue", "basis_points": rng.randrange(0, 250),
                     "floor_minor": rng.randrange(0, 5000), "ceiling_minor": rng.randrange(5000, 500000),
                     "verified_height": 1_000_000 + i, "verified": True, "digest": rng.randbytes(32).hex()})
    return json.dumps({"status": "verified", "policies": rows}, separators=(",", ":")).encode()


def inputs(rng, quick):
    text = corpus_text(8 << 20)
    sets = [("empty", b""), ("one byte", b"\x00"), ("three bytes", b"abc"), ("fee-status JSON", fee_status_json(rng, 12))]
    for n in (1, 2, 3, 4, 100, 257, 258, 259, 4096, 32767, 32768, 32769, 65534, 65535, 65536, 65537, 131070, 131071, 196606):
        sets.append((f"random {n}", rng.randbytes(n)))
    sets += [("zeros 65535", bytes(65535)), ("zeros 1 MiB", bytes(1 << 20)), ("abc pattern 300 KiB", b"abc" * 102400),
             ("long period", bytes(rng.randbytes(40000)) * 30), ("text 1 MiB", text[:1 << 20]),
             ("runs", b"".join(bytes([rng.randrange(256)]) * rng.randrange(1, 600) for _ in range(5000)))]
    if not quick:
        sets += [("random 4 MiB", rng.randbytes(4 << 20)), ("zeros 8 MiB", bytes(8 << 20)), ("text 8 MiB", text),
                 ("mixed 6 MiB", b"".join(rng.randbytes(rng.randrange(1, 3000)) + text[i * 1000:i * 1000 + rng.randrange(1, 5000)]
                                           for i in range(2000))[:6 << 20])]
    return sets, text


def makoto_compresses(sets):
    for name, data in sets:
        for chain in CHAINS:
            got = drive("gzip", chain, data=data)[0]
            check("gzip: Makoto compresses", got[0] == len(got[1]) and got[0] >= 18, f"{name} chain {chain}: {got[0]}")
            check("gzip: within the proved bound", within_bound(len(data), len(got[1]), 18), f"{name} {len(got[1])}")
            check("gzip: header matches Rust GzEncoder with Compression::fast()", got[1][:10] == bytes.fromhex("1f8b0800000000000" + "4ff"))
            check("gzip: Python gzip decompresses to the original", gzip.decompress(got[1]) == data, f"{name} chain {chain}")
            raw = drive("deflate", chain, data=data)[0]
            check("deflate: within the proved bound", within_bound(len(data), len(raw[1])), f"{name} {len(raw[1])}")
            d = zlib.decompressobj(-15)
            check("deflate: Python zlib inflates to the original", d.decompress(raw[1]) == data and d.eof and d.unused_data == b"", f"{name} chain {chain}")
            back = drive("gunzip", len(data), data=got[1])[0]
            check("round trip: Makoto gunzip of Makoto gzip", back == (len(data), data), name)
        if len(data) > 0 and name in ("fee-status JSON", "text 1 MiB", "zeros 1 MiB", "abc pattern 300 KiB"):
            small = drive("gzip", 8, data=data)[0][1]
            check("gzip: compressible inputs get smaller (route test asserts wire < decoded)", len(small) < len(data), name)


def python_streams(data, rng):
    for level in range(10):
        for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_FILTERED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE, zlib.Z_FIXED):
            for mem in (1, 8, 9):
                for wbits in (9, 12, 15):
                    if (level, mem, wbits) != (6, 8, 15) and rng.random() < 0.85:
                        continue
                    c = zlib.compressobj(level, zlib.DEFLATED, -wbits, mem, strategy)
                    yield f"raw level {level} strategy {strategy} mem {mem} wbits {wbits}", "inflate", c.compress(data) + c.flush()
        c = zlib.compressobj(level, zlib.DEFLATED, 31)
        yield f"gzip level {level}", "gunzip", c.compress(data) + c.flush()
        c = zlib.compressobj(level, zlib.DEFLATED, -15)
        parts = []
        step = max(1, len(data) // 7)
        for i in range(0, len(data), step):
            parts.append(c.compress(data[i:i + step]))
            parts.append(c.flush(zlib.Z_SYNC_FLUSH if i % 2 == 0 else zlib.Z_FULL_FLUSH))
        parts.append(c.flush())
        yield f"raw level {level} with sync and full flushes", "inflate", b"".join(parts)
        yield f"gzip.compress level {level}", "gunzip", gzip.compress(data, compresslevel=level, mtime=1700000000)


def gzip_with_fields(data, extra=None, name=None, comment=None, hcrc=False):
    flags = (4 if extra is not None else 0) | (8 if name is not None else 0) | (16 if comment is not None else 0) | (2 if hcrc else 0)
    head = bytearray(b"\x1f\x8b\x08" + bytes([flags]) + struct.pack("<I", 1700000000) + b"\x00\x03")
    if extra is not None:
        head += struct.pack("<H", len(extra)) + extra
    if name is not None:
        head += name + b"\x00"
    if comment is not None:
        head += comment + b"\x00"
    if hcrc:
        head += struct.pack("<H", zlib.crc32(head) & 0xFFFF)
    c = zlib.compressobj(6, zlib.DEFLATED, -15)
    return bytes(head) + c.compress(data) + c.flush() + struct.pack("<II", zlib.crc32(data), len(data) & 0xFFFFFFFF)


def python_compresses(sets, rng):
    count = 0
    for name, data in sets:
        if len(data) > (1 << 20):
            continue
        for label, op, stream in python_streams(data, rng):
            got = drive(op, len(data), data=stream)[0]
            check("inflate: Python output at every level and strategy inflates in Makoto", got == (len(data), data), f"{name} {label}: {got[0]}")
            count += 1
    for name, data in sets[:12]:
        for fields in ({"extra": b"AB\x02\x00hi"}, {"name": b"fee-status.json"}, {"comment": b"made by Python"}, {"hcrc": True},
                       {"extra": b"", "name": b"n", "comment": b"c", "hcrc": True}):
            stream = gzip_with_fields(data, **fields)
            check("gunzip: optional header fields", gzip.decompress(stream) == data and drive("gunzip", len(data), data=stream)[0] == (len(data), data), str(fields))
    CHECKS["inflate: Python streams inflated"] = count


def malformed(rng):
    data = b"The quick brown fox jumps over the lazy dog. " * 40
    good = gzip.compress(data, mtime=0)
    cases = []
    cases.append(("bad magic", "gunzip", b"\x1f\x8c" + good[2:], E_HEADER))
    cases.append(("bad method", "gunzip", good[:2] + b"\x07" + good[3:], E_HEADER))
    for bit in (0x20, 0x40, 0x80):
        cases.append((f"reserved flag {bit:#x}", "gunzip", good[:3] + bytes([bit]) + good[4:], E_HEADER))
    hc = gzip_with_fields(data, hcrc=True)
    cases.append(("bad header CRC", "gunzip", hc[:10] + bytes([hc[10] ^ 1]) + hc[11:], E_HEADER))
    cases.append(("bad trailer CRC", "gunzip", good[:-8] + bytes([good[-8] ^ 1]) + good[-7:], E_CHECKSUM))
    cases.append(("bad ISIZE", "gunzip", good[:-4] + struct.pack("<I", len(data) + 1), E_CHECKSUM))
    cases.append(("trailing garbage", "gunzip", good + b"\x00", E_FORMAT))
    cases.append(("second member", "gunzip", good + good, E_FORMAT))
    cases.append(("truncated trailer", "gunzip", good[:-1], E_TRUNCATED))
    cases.append(("unterminated name", "gunzip", b"\x1f\x8b\x08\x08" + bytes(6) + b"name", E_TRUNCATED))
    cases.append(("short extra", "gunzip", b"\x1f\x8b\x08\x04" + bytes(6) + b"\x10\x00abc", E_TRUNCATED))
    cases.append(("reserved block type", "inflate", b"\x07", E_FORMAT))
    cases.append(("stored LEN/NLEN mismatch", "inflate", b"\x01\x05\x00\xfa\xfe" + b"hello", E_FORMAT))
    cases.append(("stored truncated", "inflate", b"\x01\x05\x00\xfa\xff" + b"hel", E_TRUNCATED))

    def bits_to_bytes(bits):
        out = bytearray((len(bits) + 7) // 8)
        for i, b in enumerate(bits):
            out[i // 8] |= b << (i % 8)
        return bytes(out)

    def fixed_code(sym):
        if sym <= 143:
            c, n = 0x30 + sym, 8
        elif sym <= 255:
            c, n = 0x190 + sym - 144, 9
        elif sym <= 279:
            c, n = sym - 256, 7
        else:
            c, n = 0xC0 + sym - 280, 8
        return [(c >> (n - 1 - i)) & 1 for i in range(n)]

    def lsb(v, n):
        return [(v >> i) & 1 for i in range(n)]

    head = [1, 1, 0]  # final, fixed
    cases.append(("fixed literal/length symbol 286", "inflate", bits_to_bytes(head + fixed_code(286)), E_FORMAT))
    cases.append(("fixed literal/length symbol 287", "inflate", bits_to_bytes(head + fixed_code(287)), E_FORMAT))
    cases.append(("distance too far back", "inflate", bits_to_bytes(head + fixed_code(65) + fixed_code(257) + [0, 0, 0, 1, 0] + fixed_code(256)), E_FORMAT))
    cases.append(("distance code 30", "inflate", bits_to_bytes(head + fixed_code(65) + fixed_code(257) + [1, 1, 1, 1, 0] + fixed_code(256)), E_FORMAT))
    cases.append(("missing end of block", "inflate", bits_to_bytes(head + fixed_code(65)), E_TRUNCATED))
    dyn = [1, 0, 1]

    def dynamic(hlit, hdist, hclen, cl_lengths, rest):
        bits = dyn + lsb(hlit, 5) + lsb(hdist, 5) + lsb(hclen, 4)
        for v in cl_lengths:
            bits += lsb(v, 3)
        return bits_to_bytes(bits + rest)

    cases.append(("HLIT above 286", "inflate", dynamic(30, 0, 0, [0] * 4, []), E_FORMAT))
    cases.append(("HDIST above 30", "inflate", dynamic(0, 30, 0, [0] * 4, []), E_FORMAT))
    cases.append(("over-subscribed code length code", "inflate", dynamic(0, 0, 15, [1] * 19, []), E_FORMAT))
    cases.append(("incomplete code length code", "inflate", dynamic(0, 0, 15, [2] + [0] * 18, []), E_FORMAT))
    # Code-length code: symbols 16, 17, 18, 0 and 1 present with lengths (16:3, 17:3, 18:3, 0:2, 8:0, ..., 1:2).
    order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]
    cl = {0: 2, 1: 2, 18: 2, 16: 3, 17: 3}  # complete: 3/4 + 2/8
    lens = [cl.get(s, 0) for s in order]
    # canonical codes for that code-length code
    def canon(lengths):
        codes, code, bl = {}, 0, sorted(set(l for l in lengths.values() if l))
        nextc, maxl = {}, max(bl)
        count = [0] * (maxl + 1)
        for l in lengths.values():
            if l:
                count[l] += 1
        c = 0
        for b in range(1, maxl + 1):
            c = (c + count[b - 1]) << 1 if b > 1 else 0
            nextc[b] = c
        for s in sorted(lengths):
            l = lengths[s]
            if l:
                codes[s] = [(nextc[l] >> (l - 1 - i)) & 1 for i in range(l)]
                nextc[l] += 1
        return codes
    codes = canon(cl)
    cases.append(("repeat code 16 first", "inflate", dynamic(0, 0, 15, lens, codes[16] + [0, 0]), E_FORMAT))
    cases.append(("repeat past the end", "inflate", dynamic(0, 0, 15, lens, codes[18] + lsb(127, 7) + codes[18] + lsb(127, 7) + codes[18] + lsb(127, 7)), E_FORMAT))
    cases.append(("no end-of-block code", "inflate", dynamic(0, 0, 15, lens, (codes[18] + lsb(127, 7)) + (codes[18] + lsb(107, 7)) + codes[0] + codes[1]), E_FORMAT))
    cases.append(("empty input", "inflate", b"", E_TRUNCATED))
    cases.append(("empty gzip", "gunzip", b"", E_TRUNCATED))
    for name, op, stream, want in cases:
        got = drive(op, 1 << 20, data=stream)[0][0]
        check("malformed: refused with the expected code", got == want, f"{name}: {got} != {want}")
        if op == "gunzip":
            try:
                gzip.decompress(stream)
                python_ok = True
            except Exception:
                python_ok = False
            # Python 3.12 gzip reads concatenated members, skips zero padding after a member,
            # ignores the reserved FLG bits, discards FHCRC unchecked and returns b"" for an
            # empty input (zero members); Makoto refuses all five.
            stricter = name in ("second member", "trailing garbage", "bad header CRC", "empty gzip") or name.startswith("reserved flag")
            check("malformed: Python also refuses the member (or Makoto is documented stricter)", not python_ok or stricter, name)
            if python_ok:
                CHECKS["malformed: members Python accepts and Makoto refuses (documented)"] = CHECKS.get("malformed: members Python accepts and Makoto refuses (documented)", 0) + 1
    for t in range(len(good)):
        got = drive("gunzip", 1 << 20, data=good[:t])[0][0]
        check("truncation: every prefix of a member is refused", got in REFUSALS, f"t={t}: {got}")
    agree = disagree = 0
    small = gzip.compress(b"abcabcabd" * 20 + bytes(range(64)), mtime=0)
    for k in range(len(small)):
        for bit in range(8):
            bad = bytearray(small)
            bad[k] ^= 1 << bit
            got = drive("gunzip", 1 << 16, data=bytes(bad))[0]
            try:
                want = gzip.decompress(bytes(bad))
            except Exception:
                want = None
            if 4 <= k < 10:  # MTIME, XFL, OS: not covered by any check
                check("corruption: unchecked header fields still decode", got == (len(want), want))
                continue
            if k == 3 and bit >= 5:
                check("corruption: reserved FLG bits refused (RFC 1952 2.3.1; Python ignores them)", got[0] == E_HEADER)
                continue
            if got[0] >= 0:
                check("corruption: an accepted member equals Python's reading", want is not None and got[1] == want, f"k={k} bit={bit}")
            else:
                check("corruption: refused with a refusal code", got[0] in REFUSALS, f"{got[0]}")
            if (got[0] >= 0) == (want is not None):
                agree += 1
            else:
                disagree += 1
    CHECKS["corruption: single-bit flips where Makoto and Python agree"] = agree
    check("corruption: Makoto and Python agree on every other flip", disagree == 0, str(disagree))
    data = rng.randbytes(5000)
    s = gzip.compress(data)
    check("limit: one byte short is refused", drive("gunzip", len(data) - 1, data=s)[0][0] == E_LIMIT)
    check("limit: exact limit succeeds", drive("gunzip", len(data), data=s)[0] == (len(data), data))
    bomb = gzip.compress(bytes(64 << 20), compresslevel=9)
    start = time.perf_counter()
    check("limit: a 64 MiB bomb is refused at a 1 MiB limit", drive("gunzip", 1 << 20, data=bomb)[0][0] == E_LIMIT)
    CHECKS["limit: bomb refusal milliseconds"] = int((time.perf_counter() - start) * 1000)
    raw = zlib.compressobj(9, zlib.DEFLATED, -15)
    rbomb = raw.compress(bytes(4 << 20)) + raw.flush()
    check("limit: raw inflate stops at the limit", drive("inflate", 4096, data=rbomb)[0][0] == E_LIMIT)


def short_blocks(text, rng):
    """A raw stream of 120 pieces of up to 600 bytes, compressed one by one. Their stored,
    fixed and dynamic blocks come in every order, with an empty stored block between."""
    out = b""
    for _ in range(120):
        level, strategy = rng.choice([(0, zlib.Z_DEFAULT_STRATEGY), (6, zlib.Z_DEFAULT_STRATEGY),
                                      (6, zlib.Z_FIXED), (6, zlib.Z_HUFFMAN_ONLY)])
        c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
        at = rng.randrange(len(text) - 600)
        out += c.compress(text[at:at + rng.randrange(1, 600)]) + c.flush(zlib.Z_SYNC_FLUSH)
    return out + b"\x03\x00"


def long_streams(text, rng):
    """Raw streams of more than 1024 bytes, whole and then cut short or with one to three
    flipped bits. Python and Makoto must agree on the verdict, the bytes and the end of the
    stream."""
    skewed = b"".join(bytes([65 + k]) * (1 << min(k, 13)) for k in range(17))
    skewed = bytes(rng.sample(skewed, len(skewed)))  # frequencies that need codes of up to 15 bits
    sources = [(text[:20000], zlib.Z_DEFAULT_STRATEGY), (text[:6000], zlib.Z_FIXED),
               (text[:6000], zlib.Z_HUFFMAN_ONLY), (skewed, zlib.Z_HUFFMAN_ONLY),
               (fee_status_json(rng, 80), zlib.Z_DEFAULT_STRATEGY), (rng.randbytes(1200) * 3, zlib.Z_RLE)]
    streams = [short_blocks(text, rng), short_blocks(text, rng)]
    for data, strategy in sources:
        c = zlib.compressobj(6, zlib.DEFLATED, -15, 9, strategy)
        streams.append(c.compress(data) + c.flush())
    refused = accepted = 0
    for stream in streams:
        check("long streams: at least 1024 bytes", len(stream) >= 1024, str(len(stream)))
        cases = [stream, stream + b"tail"] + [stream[:len(stream) - k] for k in (1, 2, 3, 4)]
        cases += [stream[:rng.randrange(1024, len(stream))] for _ in range(20)]
        for _ in range(200):
            bad = bytearray(stream)
            for _ in range(rng.randrange(1, 4)):
                bad[rng.randrange(len(bad))] ^= 1 << rng.randrange(8)
            cases.append(bytes(bad))
        for case in cases:
            got = drive("inflate", 1 << 22, data=case)
            d = zlib.decompressobj(-15)
            try:
                want = d.decompress(case)
            except zlib.error:
                want = None
            if want is None or not d.eof:
                check("long streams: Makoto refuses what Python refuses", got[0][0] in REFUSALS, f"{got[0][0]}")
                refused += 1
            else:
                end = struct.pack(">Q", len(case) - len(d.unused_data))
                check("long streams: same bytes and end as Python", got == [(len(want), want), (0, end)], f"{got[0][0]}")
                accepted += 1
    check("long streams: both verdicts occur", min(refused, accepted) >= 100, f"{refused} {accepted}")


def empty_block_ratio(text):
    """CPU time for a stream of empty fixed blocks over the time for a stream of the same size
    with long blocks, the least of three measurements. An empty block has 10 bits, so
    whatever the decoder prepares for a block is done 800,000 times in 1 MB."""
    c = zlib.compressobj(6, zlib.DEFLATED, -15)
    long = c.compress(text) + c.flush()
    empty = b"\x02\x08\x20\x80\x00" * (len(long) // 5 - 1) + b"\x03\x00"

    def cost(stream, status):
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
        got = drive("inflate", len(text), data=stream)[0][0]
        check("empty blocks: status", got == status, str(got))
        return resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - before
    # Cut to the size of the other stream, the long one ends early.
    return min(cost(empty, 0) / cost(long[:len(empty)], E_TRUNCATED) for _ in range(3))


def performance(text, rng):
    rows = []
    samples = [("fee-status JSON (%d B)" % len(fee_status_json(random.Random(7), 12)), fee_status_json(random.Random(7), 12), 200),
               ("Python stdlib text 4 MiB", text[:4 << 20], 2), ("random 4 MiB", rng.randbytes(4 << 20), 2),
               ("zeros 4 MiB", bytes(4 << 20), 2)]
    for name, data, reps in samples:
        row = {"input": name, "bytes": len(data)}
        for chain in (8, 128):
            got = drive("bench", chain, reps, data=data)[0]
            ms = max(got[0], 1)
            size = struct.unpack(">Q", got[1])[0]
            row[f"makoto chain {chain}"] = (size / max(len(data), 1), len(data) * reps / (ms / 1000) / 1e6)
        for level in (1, 6):
            t0 = time.perf_counter()
            for _ in range(reps):
                c = gzip.compress(data, compresslevel=level, mtime=0)
            dt = time.perf_counter() - t0
            row[f"zlib level {level}"] = (len(c) / max(len(data), 1), len(data) * reps / dt / 1e6)
        rows.append(row)
    print("\ncompression ratio (output/input) and throughput (MB/s):")
    cols = ["makoto chain 8", "makoto chain 128", "zlib level 1", "zlib level 6"]
    print(f"  {'input':32s}" + "".join(f"{c:>24s}" for c in cols))
    for row in rows:
        print(f"  {row['input']:32s}" + "".join(f"{row[c][0]:>12.4f} {row[c][1]:>9.1f}  " for c in cols))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kamotsu", required=True, type=Path)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--no-build", action="store_true")
    args = ap.parse_args()
    rng = random.Random(args.seed)
    if not args.no_build:
        b = subprocess.run([str(args.kamotsu), "build"], cwd=HERE, capture_output=True, text=True)
        if b.returncode != 0:
            print(b.stdout[-4000:], b.stderr[-4000:])
            raise SystemExit("driver build failed")
    sets, text = inputs(rng, args.quick)
    makoto_compresses(sets)
    print("Makoto gzip/deflate -> Python: ok", flush=True)
    python_compresses(sets, rng)
    print("Python zlib/gzip -> Makoto: ok", flush=True)
    malformed(rng)
    print("malformed streams: ok", flush=True)
    long_streams(text, rng)
    print("long streams, whole and damaged: ok", flush=True)
    ratio = empty_block_ratio(text)
    print(f"empty blocks take {ratio:.1f} times as long as long blocks of the same size", flush=True)
    check("empty blocks: at most 10 times the cost of long blocks", ratio <= 10, f"{ratio:.1f}")
    performance(text, rng)
    print()
    for k in sorted(CHECKS):
        print(f"  {CHECKS[k]:7d}  {k}")
    print(f"all {sum(v for k, v in CHECKS.items() if 'milliseconds' not in k and 'documented' not in k and 'streams inflated' not in k)} checks passed")


if __name__ == "__main__":
    main()
