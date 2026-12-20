#!/opt/homebrew/bin/python3.12
"""Finding: libraries/pem refuses P-256 SEC1 / PKCS#8 private keys whose privateKey
OCTET STRING is shorter than 32 bytes (a scalar with leading zero bytes stripped),
which the crates the services use accept:

- p256 0.13 `SigningKey::from_pkcs8_der` / `from_sec1_der` go through
  elliptic-curve 0.13.8 `SecretKey::from_slice`, which left-pads 24..31-byte scalars
  (secret_key.rs: "Byte slices shorter than the field size are handled by zero
  padding the input", MIN_SIZE = 24).
- jsonwebtoken `EncodingKey::from_ec_pem` -> aws-lc `EC_KEY_parse_private_key`,
  which (like BoringSSL and OpenSSL) accepts any length.

pem/NOTES.md lists its deliberate differences from the Rust crates; this one is not
among them. The script builds the same key with a 32-byte and a 31-byte privateKey,
shows that `openssl pkey` accepts both and reads the same private scalar, and runs
`pem::p256_private` (op 6) and `pem::p256_sec1` (op 7) through the pem driver.

Usage: pem_short_scalar.py --driver <pem_vectors binary from libraries/pem/conformance>
"""
import argparse
import os
import random
import subprocess
import sys
import tempfile

import ec_ref as E

OID_P256 = bytes.fromhex("06082a8648ce3d030107")
ALG = bytes.fromhex("301306072a8648ce3d020106082a8648ce3d030107")


def tlv(tag, body):
    n = len(body)
    if n < 128:
        return bytes([tag, n]) + body
    if n < 256:
        return bytes([tag, 0x81, n]) + body
    return bytes([tag, 0x82, n >> 8, n & 0xff]) + body


def sec1(d_bytes, Q, with_params=True, with_public=True):
    body = tlv(0x02, b"\x01") + tlv(0x04, d_bytes)
    if with_params:
        body += tlv(0xa0, OID_P256)
    if with_public:
        body += tlv(0xa1, tlv(0x03, b"\x00" + E.enc_point(Q)))
    return tlv(0x30, body)


def pkcs8(inner):
    return tlv(0x30, tlv(0x02, b"\x00") + ALG + tlv(0x04, inner))


def record(op, data, cap=70):
    return bytes([op, 0]) + cap.to_bytes(2, "big") + len(data).to_bytes(2, "big") + data


def openssl_priv(tmp, der, name):
    path = os.path.join(tmp, name)
    open(path, "wb").write(der)
    r = subprocess.run(["openssl", "pkey", "-inform", "DER", "-in", path, "-noout", "-text"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None
    txt = r.stdout
    start = txt.index("priv:") + len("priv:")
    hexs = ""
    for line in txt[start:].split("\n")[1:]:
        if not line.startswith("    "):
            break
        hexs += line.strip().replace(":", "")
    return int(hexs, 16)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    args = ap.parse_args()
    rng = random.Random(7)
    d = rng.randrange(1 << 240, 1 << 248)          # top byte zero
    Q = E.mul(d, E.G)
    full, short = E.i2b(d, 32), E.i2b(d, 31)
    keys = {
        "sec1 32-byte": (7, sec1(full, Q)),
        "sec1 31-byte": (7, sec1(short, Q)),
        "pkcs8 32-byte": (6, pkcs8(sec1(full, Q, with_params=False))),
        "pkcs8 31-byte": (6, pkcs8(sec1(short, Q, with_params=False))),
    }
    data = b"".join(record(op, der) for op, der in keys.values())
    out = subprocess.run([args.driver], input=data, capture_output=True).stdout
    lines = out.decode().split("\n")
    refused_short = 0
    with tempfile.TemporaryDirectory() as tmp:
        for (name, (op, der)), line in zip(keys.items(), lines):
            o = openssl_priv(tmp, der, name.replace(" ", "_") + ".der")
            mk = line.split()[0] if line else "?"
            print(f"{name:14s}: openssl {'accepts, priv == d' if o == d else 'REFUSES' if o is None else 'accepts, other priv'};"
                  f" makoto pem -> {line[:24]}")
            if "31-byte" in name and o == d and mk == "E":
                refused_short += 1
    print(f"{refused_short} of 2 short-scalar keys accepted by openssl and refused by libraries/pem")
    return 0 if refused_short else 1


if __name__ == "__main__":
    sys.exit(main())
