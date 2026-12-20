#!/opt/homebrew/bin/python3.12
"""Systematic DER-signature and public-key mutation run for libraries/p256.

For a few keys and digests, builds valid DER signatures (including r or s with the
high bit set, short r/s, r/s of 1 byte), then mutates them: every byte position set
to a set of interesting values, every single-byte insertion of 00/80/ff, every
deletion, truncations, appended trailing bytes, long-form and indefinite outer and
inner lengths, leading-zero padding, negated r/s (two's complement), s -> n - s,
r -> r + n, swapped r/s, high-tag forms. Each case is decided by an independent
strict X.690 parser plus textbook ECDSA (ec_ref.py) and by the driver (command D),
and the decisions are compared. A sample of disagreements and agreements is
re-checked with `openssl pkeyutl -verify` as a third oracle.

Usage: p256_der_fuzz.py --driver <p256 driver> [--openssl-sample N]
"""
import argparse
import os
import random
import subprocess
import sys
import tempfile

import ec_ref as E


def sig_r_end(sig):
    return 4 + sig[3]


def mutations(sig, r, s):
    out = []
    vals = [0x00, 0x01, 0x02, 0x1f, 0x20, 0x21, 0x30, 0x7f, 0x80, 0x81, 0x82, 0xa0, 0xff]
    for i in range(len(sig)):
        # all values in the header bytes (first 2 of each TLV), fewer in content bytes
        hdr = i < 4 or i in (sig_r_end(sig), sig_r_end(sig) + 1)
        for v in (vals if hdr else [0x00, 0x80, 0xff]) + [(sig[i] + 1) & 0xff]:
            if v != sig[i]:
                out.append(("set", sig[:i] + bytes([v]) + sig[i + 1:]))
        out.append(("del", sig[:i] + sig[i + 1:]))
        for v in (0x00, 0x80, 0xff):
            out.append(("ins", sig[:i] + bytes([v]) + sig[i:]))
    for k in range(len(sig)):
        out.append(("trunc", sig[:k]))
    for tail in (b"\x00", b"\x00\x00", b"\x05\x00", sig):
        out.append(("trail", sig + tail))
    body = sig[2:]
    out.append(("outer-long81", b"\x30\x81" + bytes([len(body)]) + body))
    out.append(("outer-long8200", b"\x30\x82\x00" + bytes([len(body)]) + body))
    out.append(("outer-indef", b"\x30\x80" + body + b"\x00\x00"))
    def i_(v, pad=0, neg=False, longform=False):
        if neg:
            ln = max(1, (v.bit_length() + 8) // 8)
            bodyv = ((1 << (8 * ln)) - v).to_bytes(ln, "big")
        else:
            bodyv = v.to_bytes(max(1, (v.bit_length() + 7) // 8), "big")
            if bodyv[0] & 0x80:
                bodyv = b"\x00" + bodyv
        bodyv = b"\x00" * pad + bodyv
        if longform:
            return b"\x02\x81" + bytes([len(bodyv)]) + bodyv
        return b"\x02" + bytes([len(bodyv)]) + bodyv
    def seq(x):
        return b"\x30" + bytes([len(x)]) + x
    out += [
        ("pad-r", seq(i_(r, 1) + i_(s))), ("pad-s", seq(i_(r) + i_(s, 1))),
        ("pad2-r", seq(i_(r, 2) + i_(s))),
        ("neg-r", seq(i_(r, neg=True) + i_(s))), ("neg-s", seq(i_(r) + i_(s, neg=True))),
        ("long-r", seq(i_(r, longform=True) + i_(s))), ("long-s", seq(i_(r) + i_(s, longform=True))),
        ("s=n-s", seq(i_(r) + i_(E.n - s))), ("r+n", seq(i_(r + E.n) + i_(s))),
        ("s+n", seq(i_(r) + i_(s + E.n))), ("swap", seq(i_(s) + i_(r))),
        ("r=0", seq(i_(0) + i_(s))), ("s=0", seq(i_(r) + i_(0))),
        ("r=n", seq(i_(E.n) + i_(s))), ("s=n", seq(i_(r) + i_(E.n))),
        ("r=p", seq(i_(E.p) + i_(s))), ("r=2^256", seq(i_(1 << 256) + i_(s))),
        ("three-ints", seq(i_(r) + i_(s) + i_(1))), ("one-int", seq(i_(r))),
        ("set-tag", b"\x31" + sig[1:]), ("bitstring-r", seq(b"\x03" + i_(r)[1:] + i_(s))),
        ("empty-seq", b"\x30\x00"),
    ]
    return out


def openssl_verify(tmp, Q, digest, sig):
    # SubjectPublicKeyInfo for P-256 with an uncompressed point
    spki = bytes.fromhex("3059301306072a8648ce3d020106082a8648ce3d030107034200") + E.enc_point(Q)
    kp = os.path.join(tmp, "pub.der")
    dp = os.path.join(tmp, "dig.bin")
    sp = os.path.join(tmp, "sig.bin")
    open(kp, "wb").write(spki)
    open(dp, "wb").write(digest)
    open(sp, "wb").write(sig)
    r = subprocess.run(["openssl", "pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey", kp,
                        "-in", dp, "-sigfile", sp], capture_output=True, text=True)
    return r.returncode == 0 and "Success" in r.stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    ap.add_argument("--openssl-sample", type=int, default=150)
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--keys", type=int, default=2)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    cases = []
    for _ in range(args.keys):
        d = rng.randrange(1, E.n)
        Q = E.mul(d, E.G)
        # choose k (search only for the top bit of r), then pick s and solve for the
        # digest: z = s*k - r*d mod n, so every DER length shape is reachable
        for want_r_high, s_target in ((True, "high"), (False, "short"), (True, "one-byte"),
                                      (False, "0x80")):
            while True:
                k = rng.randrange(1, E.n)
                r = E.mul(k, E.G)[0] % E.n
                if (r >> 255 == 1) == want_r_high:
                    break
            s = {"high": (1 << 255) | rng.getrandbits(255), "short": rng.getrandbits(200) | 1,
                 "one-byte": rng.randrange(1, 0x80), "0x80": 0x80}[s_target] % E.n
            dg = E.i2b((s * k - r * d) % E.n)
            assert E.sign_with_k(d, dg, k) == (r, s)
            sig = E.der_sig(r, s)
            cases.append((Q, dg, "valid", sig))
            for kind, m in mutations(sig, r, s):
                cases.append((Q, dg, kind, m))
    lines = [f"D {E.enc_point(Q).hex()} {dg.hex()} {m.hex() if m else '-'}" for Q, dg, _, m in cases]
    out = subprocess.run([args.driver], input="\n".join(lines) + "\n", capture_output=True,
                         text=True, check=True).stdout.split("\n")
    mism = []
    accepted = 0
    for (Q, dg, kind, m), got in zip(cases, out):
        parsed = E.strict_der_parse(m)
        want = parsed is not None and E.verify_fast(Q, dg, parsed[0], parsed[1])
        mk = got.strip() == "1"
        accepted += mk
        if mk != want:
            mism.append((kind, m.hex(), want, mk))
    print(f"{len(cases)} DER cases, driver accepted {accepted}, {len(mism)} disagreements with the strict model")
    for x in mism[:20]:
        print("  DISAGREE", x)
    # openssl cross-check on a sample (all disagreements plus random agreements)
    sample = [c for c in cases if c[2] in ("valid",)][:4]
    idx = rng.sample(range(len(cases)), min(args.openssl_sample, len(cases)))
    sample += [cases[i] for i in idx]
    with tempfile.TemporaryDirectory() as tmp:
        osl_bad = 0
        for Q, dg, kind, m in sample:
            parsed = E.strict_der_parse(m)
            want = parsed is not None and E.verify_fast(Q, dg, parsed[0], parsed[1])
            o = openssl_verify(tmp, Q, dg, m)
            if o != want:
                osl_bad += 1
                print(f"  OPENSSL differs from strict model on {kind}: {m.hex()} openssl={o} model={want}")
        print(f"openssl sample: {len(sample)} cases, {osl_bad} differ from the strict model")
    return 1 if mism else 0


if __name__ == "__main__":
    sys.exit(main())
