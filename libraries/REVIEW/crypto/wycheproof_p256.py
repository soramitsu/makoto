#!/opt/homebrew/bin/python3.12
"""Run the Wycheproof ECDSA P-256/SHA-256 P1363 vectors that exist on this machine
(iroha_plonk_gadgets fixture, 210 vectors, 64-byte r||s signatures) through a p256
driver that speaks the line protocol of libraries/p256/conformance (command W =
verify_prehashed_raw, M = verify_sha256, J = public_key_from_coordinates).

Usage: wycheproof_p256.py --driver <path to driver binary>
"""
import argparse
import hashlib
import json
import subprocess
import sys

FIXTURE = ("/Users/takemiyamakoto/soramitsudev/iroha/crates/iroha_plonk_gadgets/tests/"
           "fixtures/wycheproof_ecdsa_secp256r1_sha256_p1363.json")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    ap.add_argument("--no-msg", action="store_true", help="skip command M (review p256_probe has no M)")
    args = ap.parse_args()
    data = json.load(open(FIXTURE))
    lines, meta = [], []
    for g in data["testGroups"]:
        key = g["key"]["uncompressed"]
        x, y = key[2:66], key[66:130]
        for t in g["tests"]:
            msg = bytes.fromhex(t["msg"])
            dig = hashlib.sha256(msg).hexdigest()
            sig = t["sig"]
            lines.append(f"W {key} {dig} {sig if sig else '-'}")
            meta.append((t["tcId"], t["result"], t["comment"], "raw"))
            if len(sig) == 128 and not args.no_msg:
                lines.append(f"M {key} {t['msg'] if t['msg'] else '-'} {sig[:64]} {sig[64:]}")
                meta.append((t["tcId"], t["result"], t["comment"], "msg"))
    out = subprocess.run([args.driver], input="\n".join(lines) + "\n", capture_output=True,
                         text=True, check=True).stdout.split("\n")
    bad = 0
    counts = {"valid": 0, "invalid": 0, "acceptable": 0}
    for (tc, res, comment, form), got in zip(meta, out):
        ok = got.strip() == "1"
        counts[res] = counts.get(res, 0) + 1
        if res == "valid" and not ok or res == "invalid" and ok:
            bad += 1
            print(f"MISMATCH tc {tc} ({form}) expected {res} got {got!r}: {comment}")
    print(f"{len(meta)} checks ({counts}), {bad} mismatches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
