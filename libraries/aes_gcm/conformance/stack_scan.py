"""Empirical check of what secret bytes are left in dead stack after seal_into/open_into.

Usage (from libraries/aes_gcm): python3.12 -B conformance/stack_scan.py C_FILE ...

Each C file is the bench package's C: `makotoc emit-c [--release] bench`.

For each C file a harness is compiled with the makoto-cgen release flags (clang -O3) and
again without optimisation: it includes the C (renaming its main), paints the 64 KiB of
stack below a noinline frame, calls the C function of seal_into or open_into once from
that frame, returns, then copies the painted range (dead memory the callees used) into a
static buffer, through a volatile pointer. Each scenario runs in a fresh process. The
runtime functions the program declares are never called and are left undefined
(-undefined dynamic_lookup).

1. The range is searched for every secret intermediate of that call, computed
   independently with conformance/reference.py: the round keys as bytes, as interleaved
   words and as bit planes, H in each form GHASH uses, the keystream, the masks and tags.
2. The scrub must reach below the deepest byte that the work writes. The depth of the
   work alone is measured with the scrub made empty.

The exit status is 1 when a secret is found or the scrub falls short. Reading dead stack
is outside C's semantics; this is evidence about one compiler and flag set, not a proof.
Registers are not examined.
"""
import re
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reference  # noqa: E402

FLAGS = ["-std=c11", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin", "-fno-stack-protector",
         "-fno-stack-check", "-D_FORTIFY_SOURCE=0", "-g0", "-w"]

KEY = bytes((0xA0 + 7 * i) % 256 for i in range(32))
NONCE = bytes(range(0x31, 0x31 + 12))
AAD = bytes(range(0x50, 0x50 + 40))
PLAIN = bytes((0x21 + 13 * i) % 256 for i in range(100))


M64 = (1 << 64) - 1


def interleaved(block):
    """The two words that aes_gcm's `load` makes of a block."""
    def spread(v):
        v = (v | (v << 16)) & 0x0000FFFF0000FFFF
        return (v | (v << 8)) & 0x00FF00FF00FF00FF
    a, b, c, d = (spread(w) for w in struct.unpack("<4I", block))
    return a | (c << 8), b | (d << 8)


def planes(block):
    """The eight planes of four copies of a block, as `transpose` leaves a round key."""
    x, y = interleaved(block)
    q = [x] * 4 + [y] * 4
    for step, shift, low in ((1, 1, 0x5555555555555555), (2, 2, 0x3333333333333333), (4, 4, 0x0F0F0F0F0F0F0F0F)):
        for i in range(8):
            if not i & step:
                t = ((q[i] >> shift) ^ q[i + step]) & low
                q[i + step] ^= t
                q[i] ^= (t << shift) & M64
    return q


def words(name, values):
    """One needle per 64-bit word; words of few distinct bytes are too common to search."""
    out = []
    for i, v in enumerate(values):
        raw = struct.pack("<Q", v)
        if len(set(raw)) > 3:
            out.append((f"{name} [{i}]", raw))
    return out


def secrets(sealed_for_tag, tampered):
    rk = reference.expand_key(KEY)
    h = reference.encrypt_block(rk, bytes(16))
    j0 = NONCE + b"\x00\x00\x00\x01"
    mask = reference.encrypt_block(rk, j0)
    c = sealed_for_tag[:-16]
    s = reference.ghash(h, reference._pad(AAD) + reference._pad(c)
                        + (8 * len(AAD)).to_bytes(8, "big") + (8 * len(c)).to_bytes(8, "big"))
    tag = bytes(a ^ b for a, b in zip(s, mask))
    cb, ks = j0, []
    for _ in range((len(c) + 15) // 16):
        cb = reference._inc32(cb)
        ks.append(reference.encrypt_block(rk, cb))
    out = [("key, first half", KEY[:16]), ("key, second half", KEY[16:])]
    for r in range(15):
        block = bytes(rk[r])
        out.append((f"round key {r}", block))
        out += words(f"round key {r} interleaved", interleaved(block))
        out += words(f"round key {r} planes", planes(block))
    for name, block in (("H = E_K(0)", h), ("GHASH output S", s)):
        high, low = struct.unpack(">QQ", block)
        flipped = [int(f"{v:064b}"[::-1], 2) for v in (high, low)]
        out.append((name, block))
        out += words(f"{name} words", (high, low, high ^ low))
        out += words(f"{name} bit-reversed", (*flipped, flipped[0] ^ flipped[1]))
    out.append(("E_K(J0) tag mask", mask))
    out += [(f"keystream block {i}", k) for i, k in enumerate(ks)]
    if tampered:
        out.append(("expected tag (secret on a failed open)", tag))
    return out


def find_functions(src):
    sig = re.compile(r"^static (mk_e\d+) (mk_fn\d+)\(mk_slice_uint8_t \*v0, mk_slice_uint8_t \*v1, "
                     r"mk_slice_uint8_t \*v2, mk_slice_uint8_t \*v3, mk_slice_uint8_t \*v4, uint64_t v5\) \{", re.M)
    hits = sig.findall(src)
    if len(hits) != 2:
        sys.exit(f"expected seal_into and open_into, found {hits}")
    return hits  # source order: seal_into, open_into


def without_scrub(src):
    """The C with an empty body for the one function that owns a 2048-byte area."""
    hits = [m for m in re.finditer(r"^static uint64_t mk_fn\d+\(uint64_t v0\) \{\n(.*?)^\}\n", src, re.M | re.S)
            if "mk_a2048_uint8_t" in m.group(1)]
    if len(hits) != 1:
        sys.exit(f"expected one scrub_stack, found {len(hits)}")
    return src[:hits[0].start(1)] + "    return 0;\n" + src[hits[0].start(1):]


HARNESS = r"""
#define main mk_bench_main
#include "{c_file}"
#undef main
static uint8_t KEY[32] = {{ {key} }};
static uint8_t NONCE[12] = {{ {nonce} }};
static uint8_t AAD[{aad_len}] = {{ {aad} }};
static uint8_t INPUT[{in_len}] = {{ {inp} }};
static uint8_t OUT[{out_len}];
static uint8_t SNAP[65536];
#define PAINT 0x5a
#define SL(a, n) (&(mk_slice_uint8_t){{ .data = (a), .len = (n) }})
__attribute__((noinline)) static int call(void) {{
    {ret_t} r = {fn}(SL(KEY, 32), SL(NONCE, 12), SL(AAD, {aad_len}), SL(INPUT, {in_len}), SL(OUT, {out_len}), 0);
    return (int)r.tag;
}}
__attribute__((noinline)) static void paint(void) {{
    volatile uint8_t area[65536];
    for (int i = 0; i < 65536; ++i) area[i] = PAINT;
}}
__attribute__((noinline)) static uint8_t *frame_top(void) {{
    volatile uint8_t marker = 0;
    return (uint8_t *)&marker;
}}
__attribute__((noinline)) static void snapshot(uint8_t *top) {{
    volatile uint8_t *p = (volatile uint8_t *)(top - 65536);
    for (int i = 0; i < 65536; ++i) SNAP[i] = p[i];
}}
int main(void) {{
    paint();
    int tag = call();
    uint8_t *top = frame_top();
    snapshot(top);
    fwrite(&tag, 1, 1, stdout);
    fwrite(OUT, 1, {out_len}, stdout);
    fwrite(SNAP, 1, 65536, stdout);
    return 0;
}}
"""


def hexes(b):
    return ", ".join(f"0x{x:02x}" for x in b)


def run(source, which, inp, out_len, tmp, level):
    (seal_t, seal_fn), (open_t, open_fn) = find_functions(source.read_text())
    ret_t, fn = (seal_t, seal_fn) if which == "seal" else (open_t, open_fn)
    harness = tmp / f"scan_{which}.c"
    harness.write_text(HARNESS.format(c_file=source, key=hexes(KEY), nonce=hexes(NONCE), aad_len=len(AAD),
                                      aad=hexes(AAD), in_len=len(inp), inp=hexes(inp), out_len=out_len,
                                      ret_t=ret_t, fn=fn))
    exe = tmp / f"scan_{which}"
    subprocess.run(["cc", level, *FLAGS, "-o", str(exe), str(harness), "-Wl,-undefined,dynamic_lookup"], check=True)
    data = subprocess.run([str(exe)], capture_output=True, check=True).stdout
    return data[0], data[1:1 + out_len], data[1 + out_len:]


def written(snap):
    """Bytes below the frame down to the deepest one that no longer holds the paint."""
    return len(snap) - next(i for i, b in enumerate(snap) if b != 0x5A)


def report(label, snap, bare, needles):
    """Prints what was found. True when nothing was and the scrub reached the deepest write."""
    found = [(name, snap.rindex(needle)) for name, needle in needles if needle in snap]
    present = sum(needle in bare for _, needle in needles)
    reach, work = written(snap), written(bare)
    covered = reach > work
    print(f"  {label}: {len(found)} of {len(needles)} secrets found ({present} without the scrub); "
          f"work {work} bytes deep, scrub to {reach}: {'ok' if covered and not found else 'FAIL'}")
    for name, at in found:
        print(f"    FOUND {name} at -{len(snap) - at} bytes below the frame")
    return covered and not found


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    sealed = reference.seal(KEY, NONCE, AAD, PLAIN)
    bad = sealed[:-1] + bytes([sealed[-1] ^ 1])
    ok = True
    for c_file in (Path(a).resolve() for a in sys.argv[1:]):
        tmp = c_file.parent / "scan"
        tmp.mkdir(exist_ok=True)
        plain = tmp / "without_scrub.c"
        plain.write_text(without_scrub(c_file.read_text()))
        for level in ("-O3", "-O0"):
            print(f"== {c_file.name} {level}")
            for label, which, inp, status, out, tag_input in (
                    ("seal_into, 100-byte plaintext", "seal", PLAIN, 0, sealed, sealed),
                    ("open_into, authentic", "open", sealed, 0, PLAIN, sealed),
                    ("open_into, last tag byte flipped", "open", bad, 1, bytes(len(PLAIN)), bad)):
                tag, got, snap = run(c_file, which, inp, len(out), tmp, level)
                assert (tag, got) == (status, out), f"{label}: disagrees with reference.py"
                bare = run(plain, which, inp, len(out), tmp, level)[2]
                needles = secrets(tag_input, status == 1)
                if status == 1:
                    needles.append(("plaintext (first 16 bytes)", PLAIN[:16]))
                ok = report(label, snap, bare, needles) and ok
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
