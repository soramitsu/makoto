#!/opt/homebrew/bin/python3.12
"""Finding: libraries/p256 RFC 6979 nonces differ from p256 0.13 (the crate the services
pin) whenever the 32-byte digest is >= n.

p256/NOTES.md states `sign_prehashed_rfc6979` "= p256 0.13 SigningKey::sign_prehash" and
"RFC 6979 signatures equal p256 0.13's byte for byte". p256 0.13 signs through ecdsa
0.16.9 `sign_prehash` -> `bits2field` (no reduction) -> rfc6979 0.4.0 `generate_k`, which
feeds the digest into HMAC-DRBG unreduced. libraries/p256 `rfc6979_core` reduces it
first (`h1 = reduce_once(load_be(digest), N)`, strict RFC 6979 bits2octets), which is
what rfc6979 0.6 / p256 0.14 do. For digest < n both agree; for digest >= n (about 2^-32
of SHA-256 outputs, any caller-chosen prehash) they differ.

Usage: p256_rfc6979_vs_p256_0_13.py --driver <p256 driver binary>
(the driver speaks the K/R line protocol of p256_probe or p256/conformance)
"""
import argparse
import subprocess
import sys

import ec_ref as E


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    args = ap.parse_args()
    d = 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721  # RFC 6979 A.2.5
    digests = [
        bytes(32),                                  # 0          (< n: both agree)
        E.i2b(E.n - 1),                             # n - 1      (< n: both agree)
        E.i2b(E.n),                                 # n          (>= n: differ)
        E.i2b(E.n + 1),                             # n + 1
        b"\xff" * 32,                               # 2^256 - 1
        E.i2b(E.n + 0x1234567),
    ]
    lines = []
    for dg in digests:
        lines.append(f"K {E.i2b(d).hex()} {dg.hex()}")
        lines.append(f"R {E.i2b(d).hex()} {dg.hex()}")
    out = subprocess.run([args.driver], input="\n".join(lines) + "\n", capture_output=True,
                         text=True, check=True).stdout.split("\n")
    differ = 0
    for i, dg in enumerate(digests):
        k_strict = E.nonce_rfc6979(d, dg)
        k_crate = E.nonce_rfc6979_crate_0_4(d, dg)
        kline, rline = out[2 * i].split(), out[2 * i + 1].split()
        k_mk = int(kline[1], 16)
        sig_mk = rline[1]
        r1, s1 = E.sign_with_k(d, dg, k_crate)
        sig_crate = (E.i2b(r1) + E.i2b(s1)).hex()
        ge_n = E.b2i(dg) >= E.n
        same_as_crate = sig_mk == sig_crate
        print(f"digest {'>= n' if ge_n else '<  n'} {dg.hex()[:16]}..: "
              f"makoto k == strict RFC 6979: {k_mk == k_strict}; "
              f"makoto signature == p256 0.13 model: {same_as_crate}")
        if not same_as_crate:
            differ += 1
            print(f"   makoto    r||s {sig_mk}")
            print(f"   p256 0.13 r||s {sig_crate}")
            # both are valid signatures
            Q = E.mul(d, E.G)
            r0, s0 = int(sig_mk[:64], 16), int(sig_mk[64:], 16)
            assert E.verify(Q, dg, r0, s0) and E.verify(Q, dg, r1, s1)
    print(f"{differ} of {len(digests)} digests give a signature that differs from p256 0.13")
    return 0 if differ else 1


if __name__ == "__main__":
    sys.exit(main())
