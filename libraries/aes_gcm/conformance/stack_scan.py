"""Empirical check of what secret bytes are left in dead stack after seal_into/open_into.

Usage (from libraries/aes_gcm, after conformance/check_wipes.py has written
target/asm/bench_release.c):

    python3.12 -B conformance/stack_scan.py [C file ...]

Default C files: target/asm/before/bench_release.c (the library before the wiping
change, if present) and target/asm/bench_release.c (current). Each is the release C of
the bench package from the frozen makotoc.

For each C file a harness is compiled with the makoto-cgen release flags (clang -O3):
it includes the C (renaming its main), calls the C function of seal_into or open_into
once from a noinline frame, returns, then copies the 64 KiB of stack below that frame
(dead memory the callees used) into a static buffer, through a volatile pointer, and
searches it for every secret intermediate of that call, computed independently with
conformance/reference.py. Each scenario runs in a fresh process. The runtime
functions the program declares are never called and are left undefined
(-undefined dynamic_lookup).

Reading dead stack is outside C's semantics; this is evidence about one compiler and
flag set, not a proof. Registers are not examined.
"""
import re
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent
sys.path.insert(0, str(HERE))
import reference  # noqa: E402

FLAGS = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin", "-fno-stack-protector",
         "-fno-stack-check", "-D_FORTIFY_SOURCE=0", "-g0", "-w"]

KEY = bytes((0xA0 + 7 * i) % 256 for i in range(32))
NONCE = bytes(range(0x31, 0x31 + 12))
AAD = bytes(range(0x50, 0x50 + 40))
PLAIN = bytes((0x21 + 13 * i) % 256 for i in range(100))


def le_words(block):
    return struct.unpack("<QQ", block)


def polyval_key(h):
    """The (key_high, key_low) words ghash::new stores for hash subkey h (RFC 8452 A)."""
    rev = h[::-1]
    low, high = le_words(rev)
    carry = high >> 63
    m64 = (1 << 64) - 1
    xl = ((low << 1) & m64) ^ carry
    xh = ((high << 1) & m64) ^ (low >> 63) ^ (0xC200000000000000 if carry else 0)
    mx = struct.pack("<QQ", xl, xh)
    low, high = le_words(mx)
    key_high = (high >> 1) ^ (0xE100000000000000 if low & 1 else 0)
    key_low = (low >> 1) | ((high << 63) & m64)
    return mx, struct.pack("<QQ", key_high, key_low)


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
    mx, pkey = polyval_key(h)
    out = [("key (= round keys 0 and 1, start of the expanded key)", KEY)]
    out += [(f"round key {r}", bytes(rk[r])) for r in range(2, 15)]
    out += [("H = E_K(0)", h), ("H reversed (ghash::new)", h[::-1]), ("mul_x(H reversed) (ghash::new)", mx),
            ("polyval key words (GHash state)", pkey), ("E_K(J0) tag mask", mask),
            ("first keystream block", ks[0]), ("last keystream block", ks[-1]),
            ("GHASH output S", s), ("S reversed (polyval::finalize)", s[::-1])]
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
#define SL(a, n) (&(mk_slice_uint8_t){{ .data = (a), .len = (n) }})
__attribute__((noinline)) static int call(void) {{
    {ret_t} r = {fn}(SL(KEY, 32), SL(NONCE, 12), SL(AAD, {aad_len}), SL(INPUT, {in_len}), SL(OUT, {out_len}), 0);
    return (int)r.tag;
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


def run(c_file, which, inp, out_len, tmp):
    src = c_file.read_text()
    (seal_t, seal_fn), (open_t, open_fn) = find_functions(src)
    ret_t, fn = (seal_t, seal_fn) if which == "seal" else (open_t, open_fn)
    harness = tmp / f"scan_{which}.c"
    harness.write_text(HARNESS.format(c_file=c_file, key=hexes(KEY), nonce=hexes(NONCE), aad_len=len(AAD),
                                      aad=hexes(AAD), in_len=len(inp), inp=hexes(inp), out_len=out_len,
                                      ret_t=ret_t, fn=fn))
    exe = tmp / f"scan_{which}"
    subprocess.run(["cc", *FLAGS, "-o", str(exe), str(harness), "-Wl,-undefined,dynamic_lookup"], check=True)
    data = subprocess.run([str(exe)], capture_output=True, check=True).stdout
    return data[0], data[1:1 + out_len], data[1 + out_len:]


def report(label, snap, needles):
    print(f"  {label}:")
    for name, needle in needles:
        hits = [m.start() for m in re.finditer(re.escape(needle), snap)]
        halves = sum(snap.count(needle[i:i + 8]) for i in (0, 8)) if len(needle) == 16 else 0
        where = ", ".join(f"-{65536 - h}" for h in hits[:6]) if hits else ""
        extra = f" (8-byte halves seen {halves} times)" if not hits and halves else ""
        print(f"    {'FOUND' if hits else 'absent':6} {name}" + (f" at {where} bytes below the frame" if hits else "") + extra)


def main():
    files = [Path(a).resolve() for a in sys.argv[1:]] or [
        p for p in (PKG / "target/asm/before/bench_release.c", PKG / "target/asm/bench_release.c") if p.exists()]
    sealed = reference.seal(KEY, NONCE, AAD, PLAIN)
    bad = sealed[:-1] + bytes([sealed[-1] ^ 1])
    for c_file in files:
        tmp = c_file.parent / "scan"
        tmp.mkdir(exist_ok=True)
        print(f"== {c_file.relative_to(PKG)}")
        tag, out, snap = run(c_file, "seal", PLAIN, len(PLAIN) + 16, tmp)
        assert tag == 0 and out == sealed, "seal_into disagrees with reference.py"
        report("seal_into, 100-byte plaintext", snap, secrets(sealed, False))
        tag, out, snap = run(c_file, "open", sealed, len(PLAIN), tmp)
        assert tag == 0 and out == PLAIN, "open_into disagrees with reference.py"
        report("open_into, authentic", snap, secrets(sealed, False) + [("plaintext (first 16 bytes)", PLAIN[:16])])
        tag, out, snap = run(c_file, "open", bad, len(PLAIN), tmp)
        assert tag == 1 and out == bytes(len(PLAIN)), "failed open_into wrote to out"
        report("open_into, last tag byte flipped (refused; out unchanged)", snap,
               secrets(bad, True) + [("plaintext (first 16 bytes)", PLAIN[:16])])


if __name__ == "__main__":
    main()
