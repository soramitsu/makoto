"""Compare Makoto AES-256-GCM (checked native build) with independent references.

1. Validate reference.py against the typed McGrew-Viega AES-256 cases 13 to 18.
2. Run the same known answers, their negatives, random keys, nonces and AAD with
   every plaintext length 0..300, malformed lengths, tampering, and multi-megabyte
   inputs through the Makoto driver, and compare every output byte and status with
   reference.py.
3. Cross-check against the OpenSSL CLI where it can act as an oracle: GMAC (AAD only,
   empty plaintext) and the AES-256-CTR keystream starting at inc32(J0).

Run from anywhere: python3.12 -B compare.py --kamotsu PATH [--quick]
"""
import argparse
import random
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reference  # noqa: E402
import vectors  # noqa: E402


def record(op, key, nonce, aad, msg):
    return bytes([op, len(key)]) + key + bytes([len(nonce)]) + nonce + struct.pack(">I", len(aad)) + aad + struct.pack(">I", len(msg)) + msg


def expected(op, key, nonce, aad, msg):
    if len(key) != 32 or len(nonce) != 12:
        return (1, b"")
    if op == 1:
        return (0, reference.seal(key, nonce, aad, msg))
    if len(msg) < 16:
        return (1, b"")
    p = reference.open_(key, nonce, aad, msg)
    return (2, b"") if p is None else (0, p)


def run_driver(binary, cases):
    data = b"".join(record(*c) for c in cases) + b"\x00"
    out = subprocess.run([binary], input=data, capture_output=True, check=True).stdout
    results, at = [], 0
    while at < len(out):
        status = out[at]
        n = struct.unpack(">I", out[at + 1:at + 5])[0]
        results.append((status, out[at + 5:at + 5 + n]))
        at += 5 + n
    return results


def openssl_gmac(key, iv, aad):
    r = subprocess.run(["openssl", "mac", "-cipher", "AES-256-GCM", "-macopt", "hexkey:" + key.hex(),
                        "-macopt", "hexiv:" + iv.hex(), "GMAC"], input=aad, capture_output=True, check=True)
    return bytes.fromhex(r.stdout.decode().strip())


def openssl_ctr(key, iv, data):
    counter = iv + b"\x00\x00\x00\x02"
    r = subprocess.run(["openssl", "enc", "-aes-256-ctr", "-K", key.hex(), "-iv", counter.hex()],
                       input=data, capture_output=True, check=True)
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kamotsu", required=True, type=Path)
    ap.add_argument("--quick", action="store_true", help="skip the multi-megabyte cases")
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()

    for name, k, iv, a, p, c, t in vectors.CASES:
        k, iv, a, p, c, t = (bytes.fromhex(x) for x in (k, iv, a, p, c, t))
        assert reference.seal(k, iv, a, p) == c + t, f"reference disagrees with case {name}"
        assert reference.open_(k, iv, a, c + t) == p
    print("reference.py reproduces McGrew-Viega AES-256 cases 13-18 (seal and open).", flush=True)

    rng = random.Random(args.seed)
    cases = []
    for name, k, iv, a, p, c, t in vectors.CASES:
        k, iv, a, p, c, t = (bytes.fromhex(x) for x in (k, iv, a, p, c, t))
        if len(iv) != 12:
            cases.append((1, k, iv, a, p))  # non-96-bit IV: Makoto refuses with Length
            continue
        cases += [(1, k, iv, a, p), (2, k, iv, a, c + t), (2, k, iv, a + b"\x00", c + t),
                  (2, k, iv, a, c + bytes([t[0] ^ 0x80]) + t[1:])]
    for n in range(0, 301):
        key, nonce = rng.randbytes(32), rng.randbytes(12)
        aad = rng.randbytes(rng.randrange(0, 301))
        msg = rng.randbytes(n)
        sealed = reference.seal(key, nonce, aad, msg)
        flip = rng.randrange(len(sealed))
        tampered = sealed[:flip] + bytes([sealed[flip] ^ (1 << rng.randrange(8))]) + sealed[flip + 1:]
        other_nonce = nonce[:11] + bytes([nonce[11] ^ 1])
        cases += [(1, key, nonce, aad, msg), (2, key, nonce, aad, sealed), (2, key, nonce, aad, tampered),
                  (2, key, other_nonce, aad, sealed)]
        if aad:
            cases.append((2, key, nonce, aad[:-1], sealed))
    key, nonce = rng.randbytes(32), rng.randbytes(12)
    for bad_key in (31, 33, 16, 0):
        cases.append((1, rng.randbytes(bad_key), nonce, b"", b"x"))
    for bad_nonce in (0, 8, 11, 13, 16):
        cases.append((1, key, rng.randbytes(bad_nonce), b"", b"x"))
        cases.append((2, key, rng.randbytes(bad_nonce), b"", bytes(16)))
    for short in range(0, 16):
        cases.append((2, key, nonce, b"", rng.randbytes(short)))

    binary = HERE / "target/debug/aes_gcm_vectors"
    subprocess.run([str(args.kamotsu), "build"], cwd=HERE, check=True, capture_output=True)
    got = run_driver(binary, cases)
    assert len(got) == len(cases), (len(got), len(cases))
    statuses = {}
    for i, (case, result) in enumerate(zip(cases, got)):
        want = expected(*case)
        if result != want:
            raise SystemExit(f"case {i} (op {case[0]}, key {len(case[1])}, nonce {len(case[2])}, aad {len(case[3])}, msg {len(case[4])}): Makoto {result[0]} {result[1][:32].hex()} != reference {want[0]} {want[1][:32].hex()}")
        statuses[want[0]] = statuses.get(want[0], 0) + 1
    print(f"native Makoto matched reference.py on {len(cases)} records "
          f"(ok {statuses.get(0, 0)}, length refusals {statuses.get(1, 0)}, authentication refusals {statuses.get(2, 0)}).", flush=True)

    checks = 0
    for n in (0, 1, 15, 16, 17, 64, 300):
        key, nonce = rng.randbytes(32), rng.randbytes(12)
        aad = rng.randbytes(rng.randrange(0, 200))
        msg = rng.randbytes(n)
        (status, sealed), = run_driver(binary, [(1, key, nonce, aad, msg)])
        assert status == 0 and sealed[:n] == openssl_ctr(key, nonce, msg), "CTR keystream differs from OpenSSL"
        if n == 0:
            assert sealed == openssl_gmac(key, nonce, aad), "GMAC differs from OpenSSL"
        checks += 1
    for alen in (0, 1, 16, 17, 255, 1000):
        key, nonce, aad = rng.randbytes(32), rng.randbytes(12), rng.randbytes(alen)
        (status, tag), = run_driver(binary, [(1, key, nonce, aad, b"")])
        assert status == 0 and tag == openssl_gmac(key, nonce, aad), "GMAC differs from OpenSSL"
        checks += 1
    print(f"OpenSSL {subprocess.run(['openssl', 'version'], capture_output=True, text=True).stdout.split()[1]} "
          f"agreed on {checks} CTR keystreams and GMAC tags.", flush=True)

    if not args.quick:
        big = []
        for size in (3 * 1024 * 1024 + 7, 1024 * 1024):
            key, nonce = rng.randbytes(32), rng.randbytes(12)
            aad, msg = rng.randbytes(1000), rng.randbytes(size)
            sealed = reference.seal(key, nonce, aad, msg)
            assert sealed[:size] == openssl_ctr(key, nonce, msg)
            big.append(((1, key, nonce, aad, msg), (0, sealed)))
            big.append(((2, key, nonce, aad, sealed), (0, msg)))
            bad = bytearray(sealed)
            bad[size // 2] ^= 4
            big.append(((2, key, nonce, aad, bytes(bad)), (2, b"")))
        got = run_driver(binary, [c for c, _ in big])
        for (case, want), result in zip(big, got):
            assert result == want, f"multi-megabyte case op {case[0]} size {len(case[4])} differs"
        print(f"native Makoto matched reference.py and OpenSSL CTR on {len(big)} multi-megabyte records "
              f"(3 MiB + 7 and 1 MiB: seal, open, tampered open).", flush=True)


if __name__ == "__main__":
    main()
