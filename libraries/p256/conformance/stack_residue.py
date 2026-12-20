#!/usr/bin/env python3.12
"""Run-time check that the secret entry points leave no secret on the stack.

Builds the release C of libraries/p256 (library shape, the same C and clang flags as
ct_check.py), links it with a small C harness and calls each exported secret function
from main(). After each call the harness reads the stack area below main's frame (a large
uninitialised local of a function compiled at -O0, which lies where the library's frames
were) and reports every 8-byte window that equals an 8-byte piece of a known secret: the
key d and the nonce k (big-endian bytes and little-endian 64-bit limbs), d, k and k^-1 in
Montgomery form, the HMAC-DRBG states K and V of RFC 6979 and the HMAC key pads K ^ ipad
and K ^ opad. The secrets come from p256_ref.py. It also counts the aligned non-zero
words in that area that do not look like user-space addresses (saved frame pointers and
return addresses are expected), and prints the first few.

The same harness is then linked against two altered copies of the C, which must show
residues: one without the stack scrub (the explicit zeroize wipes kept) and one without
the scrub and the wipes. That shows the probe can see what it looks for.

The harness calls the library through a small assembly trampoline that records the
caller-saved registers (x0..x17, q0..q31) as the library returns and then zeroes them, so
the stack probe sees memory only (without that, the harness's own stack probe routine
spills a register the library left holding a secret limb, and the probe reports it). The
register record is printed as information: the shipped code does not clear registers. A
fourth build adds clang's zero_call_used_regs("all") to the entry functions, a change of
the C emitter proposed in NOTES.md, and shows that it clears them.

What it cannot see: the caller's own copies (main's frame), anything outside the 64 KiB
below main, inputs other than the one key and digest used, and other compilers or targets.
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ct_check  # noqa: E402
import p256_ref as ref  # noqa: E402

N = ref.N
R = 2**256

HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { uint8_t data[32]; } a32;
typedef struct { uint8_t data[64]; } a64;
typedef struct { uint8_t data[65]; } a65;
typedef struct { uint8_t *data; uint64_t len; } slice;

uint8_t makoto_4p256_4p256_secret_key_valid(const a32 *);
uint8_t makoto_4p256_4p256_public_key_from_secret(const a32 *, a65 *);
uint8_t makoto_4p256_4p256_sign_prehashed(const a32 *, const a32 *, const a32 *, a64 *);
uint8_t makoto_4p256_4p256_rfc6979_nonce(const a32 *, const a32 *, a32 *);
uint8_t makoto_4p256_4p256_sign_prehashed_rfc6979(const a32 *, const a32 *, a64 *);
uint8_t makoto_4p256_4p256_sign_sha256(const a32 *, const slice *, a64 *);

typedef uint64_t (*fn4)(uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t call_and_capture(uint64_t, uint64_t, uint64_t, uint64_t, void *);
uint64_t regdump[18 + 64];
#define CALL(f, a, b, c, d) call_and_capture((uint64_t)(a), (uint64_t)(b), (uint64_t)(c), (uint64_t)(d), (void *)(f))

#define AREA 65536
static uint64_t patterns[256];
static int npatterns;
static int others;

/* Compiled at -O0 with the rest of this file: buf is not initialised, so it holds what
   the previous call left below main's frame. */
__attribute__((noinline)) static int probe(const char *label) {
    volatile uint8_t buf[AREA];
    int hits = 0;
    for (int i = 0; i + 8 <= AREA; i++) {
        uint64_t w = 0;
        for (int j = 0; j < 8; j++) w |= (uint64_t)buf[i + j] << (8 * j);
        if (w == 0) continue;
        if ((i & 7) == 0 && !(w >= 0x100000000ULL && w < 0x300000000ULL)) {
            /* an aligned non-zero word that does not look like a user-space address */
            if (others < 6) printf("  other %s: %016llx at %d below the probe top\n", label, (unsigned long long)w, AREA - i);
            others++;
        }
        for (int p = 0; p < npatterns; p++) {
            if (w == patterns[p]) {
                if (hits < 8) printf("  residue %s: pattern %d at %d below the probe top\n", label, p, AREA - i);
                hits++;
            }
        }
    }
    return hits;
}

/* the caller-saved registers the library returned with (regdump[0] is the result) */
static int registers(const char *label) {
    int hits = 0;
    for (int r = 1; r < 18 + 64; r++) {
        for (int p = 0; p < npatterns; p++) {
            if (regdump[r] == patterns[p] && regdump[r] != 0) {
                if (hits < 8) printf("  register %s: pattern %d in %s%d\n", label, p,
                                     r < 18 ? "x" : "q", r < 16 ? r : (r < 18 ? 17 : (r - 18) / 2));
                hits++;
            }
        }
    }
    return hits;
}

/* clear the probe area so that each call is measured on its own */
__attribute__((noinline)) static void clear(void) {
    volatile uint8_t buf[AREA];
    for (int i = 0; i < AREA; i++) buf[i] = 0;
}

static int hexval(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

int main(int argc, char **argv) {
    /* argv[1]: d hex, argv[2]: digest hex, argv[3]: k hex, then patterns as 16-hex words */
    a32 d, digest, k, nonce;
    a64 sig;
    a65 pub;
    for (int i = 0; i < 32; i++) {
        d.data[i] = (uint8_t)(hexval(argv[1][2 * i]) * 16 + hexval(argv[1][2 * i + 1]));
        digest.data[i] = (uint8_t)(hexval(argv[2][2 * i]) * 16 + hexval(argv[2][2 * i + 1]));
        k.data[i] = (uint8_t)(hexval(argv[3][2 * i]) * 16 + hexval(argv[3][2 * i + 1]));
    }
    for (int a = 4; a < argc && npatterns < 256; a++) {
        uint64_t w = 0;
        for (int j = 0; j < 16; j++) w = (w << 4) | (uint64_t)hexval(argv[a][j]);
        patterns[npatterns++] = w;
    }
    uint8_t msg[6] = {'s', 'a', 'm', 'p', 'l', 'e'};
    slice m = {msg, 6};
    int total = 0, regs = 0, ok = 1;
#define RUN(label, f, a, b, c, d) clear(); ok &= (int)CALL(f, a, b, c, d); total += probe(label); regs += registers(label)
    RUN("secret_key_valid", makoto_4p256_4p256_secret_key_valid, &d, 0, 0, 0);
    RUN("public_key_from_secret", makoto_4p256_4p256_public_key_from_secret, &d, &pub, 0, 0);
    RUN("sign_prehashed", makoto_4p256_4p256_sign_prehashed, &d, &digest, &k, &sig);
    RUN("rfc6979_nonce", makoto_4p256_4p256_rfc6979_nonce, &d, &digest, &nonce, 0);
    RUN("sign_prehashed_rfc6979", makoto_4p256_4p256_sign_prehashed_rfc6979, &d, &digest, &sig, 0);
    RUN("sign_sha256", makoto_4p256_4p256_sign_sha256, &d, &m, &sig, 0);
    printf("non-zero words in the probe area that are not addresses: %d\n", others);
    printf("calls %s, %d patterns, %d register residues, %d residues\n", ok ? "succeeded" : "FAILED", npatterns, regs, total);
    return ok ? 0 : 2;
}
"""


# Calls the library function in x4 with the arguments in x0..x3, then stores the
# caller-saved registers (x0..x15, x17, q0..q31) in `regdump` and zeroes them before it
# returns, so that the stack probe that follows sees only what the library left in memory.
TRAMPOLINE = r"""
    .text
    .globl _call_and_capture
    .p2align 2
_call_and_capture:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    blr x4
    adrp x16, _regdump@PAGE
    add x16, x16, _regdump@PAGEOFF
    stp x0, x1, [x16, #0]
    stp x2, x3, [x16, #16]
    stp x4, x5, [x16, #32]
    stp x6, x7, [x16, #48]
    stp x8, x9, [x16, #64]
    stp x10, x11, [x16, #80]
    stp x12, x13, [x16, #96]
    stp x14, x15, [x16, #112]
    stp x17, xzr, [x16, #128]
""" + "".join("    stp q%d, q%d, [x16, #%d]\n" % (i, i + 1, 144 + 16 * i) for i in range(0, 32, 2)) + \
    "".join("    mov x%d, #0\n" % i for i in list(range(1, 16)) + [17]) + \
    "".join("    movi v%d.2d, #0\n" % i for i in range(32)) + r"""
    and x0, x0, #0xff
    ldp x29, x30, [sp], #16
    ret
"""


def words(b):
    """8-byte pieces of b as the little-endian u64 a load of those bytes gives."""
    return [int.from_bytes(b[i:i + 8], "little") for i in range(0, len(b) - 7, 8)]


def limbs_le(v):
    return [(v >> (64 * i)) & (2**64 - 1) for i in range(4)]


def secret_patterns(d, digest):
    k = ref.rfc6979_k(d, digest)
    pats = set()
    for v in (d, k):
        pats.update(words(v.to_bytes(32, "big")))
        pats.update(limbs_le(v))
    for v in (d * R % N, k * R % N, pow(k, -1, N) * R % N, pow(k, -1, N)):
        pats.update(limbs_le(v))
    # RFC 6979 DRBG states and HMAC key pads, initial and final
    drbg = ref.HmacDrbg(d.to_bytes(32, "big"), digest, b"")
    states = [(drbg.k, drbg.v)]
    drbg.fill_bytes(32)
    states.append((drbg.k, drbg.v))
    for kk, vv in states:
        pats.update(words(kk))
        pats.update(words(vv))
        pats.update(words(bytes(x ^ 0x36 for x in kk)))
        pats.update(words(bytes(x ^ 0x5C for x in kk)))
    pats.discard(0)
    return sorted(pats), k


def build_and_run(work, c_text, label, d, digest, k, pats):
    lib_c = os.path.join(work, label + ".c")
    with open(lib_c, "w") as f:
        f.write(c_text)
    lib_o = os.path.join(work, label + ".o")
    ct_check.run(ct_check.cc_args(ct_check.TARGET) + ["-c", lib_c, "-o", lib_o])
    h_c = os.path.join(work, "harness.c")
    with open(h_c, "w") as f:
        f.write(HARNESS)
    t_s = os.path.join(work, "trampoline.s")
    with open(t_s, "w") as f:
        f.write(TRAMPOLINE)
    exe = os.path.join(work, label + "_residue")
    ct_check.run(["clang", "-target", ct_check.TARGET, "-std=c11", "-O0", "-w", h_c, t_s, lib_o, "-o", exe])
    args = [exe, d.to_bytes(32, "big").hex(), digest.hex(), k.to_bytes(32, "big").hex()] + \
        ["%016x" % p for p in pats]
    out = subprocess.run(args, capture_output=True, text=True)
    return out.returncode, out.stdout + out.stderr


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--work", default=os.path.join(ct_check.PKG, "target", "ct", "residue"))
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    c_path, core_path, version = ct_check.emit(ct_check.PKG, True, args.work)
    c_text = open(c_path).read()
    names = ct_check.core_names(core_path)
    sym = {v: k for k, v in names.items()}
    scrub = sym[ct_check.SCRUB][1:]

    d = 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
    digest = hashlib.sha256(b"sample").digest()
    pats, k = secret_patterns(d, digest)

    no_scrub = re.sub(r"\b%s\(UINT64_C\(\d+\)\)" % scrub, "UINT64_C(0)", c_text)
    assert no_scrub != c_text
    no_wipe = re.sub(r"(static int64_t mk_os_wipe\(volatile uint8_t \*data, uint64_t len\) \{)",
                     r"\1 (void)data; (void)len; return 0;", no_scrub)
    assert no_wipe != no_scrub
    # proposal, not the shipped code: clang's zero_call_used_regs("all") on the entries
    zero_regs = c_text
    for e in ct_check.ENTRIES:
        fn = sym[e][1:]
        zero_regs = re.sub(r"^static ([^\n;(]*\b%s\()" % fn,
                           r'__attribute__((zero_call_used_regs("all"))) static \1', zero_regs, flags=re.M)
    assert zero_regs != c_text

    print("p256 stack residue check, %s, %s" % (ct_check.TARGET, version))
    print("work files: %s" % args.work)
    ok = True
    reg_hits = []
    for label, text, want in [("release", c_text, False), ("no-scrub", no_scrub, True),
                              ("no-scrub-no-wipe", no_wipe, True), ("zero-call-used-regs", zero_regs, False)]:
        code, out = build_and_run(args.work, text, label, d, digest, k, pats)
        m = re.search(r"(\d+) register residues, (\d+) residues", out)
        hits = int(m.group(2)) if m else -1
        reg_hits.append((label, int(m.group(1)) if m else -1))
        good = code == 0 and ((hits > 0) if want else (hits == 0))
        ok = ok and good
        print("%s %-18s %s" % ("ok  " if good else "FAIL", label,
                               "expected residues, " if want else "expected none, ") + out.strip().splitlines()[-1])
        if not want or not good:
            for line in out.strip().splitlines()[:-1]:
                print("     " + line)
    print("Registers the library returns with (caller-saved x0..x17 and q0..q31, informative):")
    for label, n in reg_hits:
        print("     %-20s %d secret words in registers after the calls" % (label, n))
    print("RESULT: %s (stack only; registers are not cleared by the shipped code, see NOTES.md)" %
          ("PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
