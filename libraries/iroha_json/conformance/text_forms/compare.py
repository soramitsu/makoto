"""Check iroha_json's hash, proposal id, dataspace, public key and name forms.

Known answers, each labelled by where it comes from:
- rust: a value copied verbatim from Iroha's tests or fixtures at db4e1e46
  (file named in the label), or a value a Rust program wrote: the 183
  `genesis.public_key` files (PublicKey Display) and `genesis.expected_hash`
  files (the Hash literal) that kagami wrote for local test networks
  (see iroha_genesis/conformance/signed_genesis), and Niue's fixtures;
- rule: generated here by a Python re-implementation of the Rust rule
  (CRC-16/CCITT-FALSE literal, hex forms, digit rules), checked first against
  the Rust vectors of norito/src/literal.rs;
- stricter: Rust accepts, this port refuses on purpose (NOTES.md).

Runs the driver natively (default), falling back to the reference
interpreter when the build is refused; prints which ran.
"""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NAME = "iroha_text_forms"
LIBRARIES = HERE.parents[2]
GENESIS_ROOT = Path.home() / "soramitsudev/byacco2/.local"


def crc16(data):
    """CRC-16/CCITT-FALSE (norito/src/literal.rs)."""
    crc = 0xFFFF
    for b in data:
        crc ^= b << 8
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1021) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return crc


def literal(tag, body):
    return f"{tag}:{body}#{crc16(f'{tag}:{body}'.encode()):04X}"


# norito/src/literal.rs tests and an iroha_config fixture (Rust).
for tag, body, want in [("x", "6", "x:6#01FE"), ("x", "16111", "x:16111#0000"),
                        ("x", "243060", "x:243060#FFFF"),
                        ("hash", "0" * 63 + "1", "hash:" + "0" * 63 + "1#C50E")]:
    assert literal(tag, body) == want, (tag, body, literal(tag, body))


# Multicodec -> account-address curve id (public_key_text).
CURVES = {0xED: 1, 0xEE: 2, 0xEA: 3, 0xE7: 4, 0xEB: 5, 0x1306: 15, 0x1212: 16}


def varint(text, at):
    """Unsigned LEB128 in hex text from character at; returns (value, end)."""
    value = shift = 0
    while True:
        b = int(text[at:at + 2], 16)
        at += 2
        value |= (b & 0x7F) << shift
        shift += 7
        if b < 0x80:
            return value, at


def js(text):
    return json.dumps(text, ensure_ascii=False).encode()


def rec(op, data):
    return bytes([op]) + len(data).to_bytes(2, "big") + data


def cases(niue, genesis_root):
    rng = random.Random(20261219)
    out = []

    def add(kind, label, op, data, expect):
        out.append((f"{kind}: {label}", rec(op, data), expect))

    # Hash, Display/FromStr (hash.rs tests from_str_uses_fixed_bytes_without_allocations,
    # from_str_rejects_even_lsb).
    for b in [0, 1, 0x5A, 0xA5, 0xFE, 0xFF]:
        h = bytes([b] * 31 + [b | 1])
        for form in (h.hex(), h.hex().upper(), "0x" + h.hex(), "0X" + h.hex().upper()):
            add("rust", f"hash.rs from_str {form[:10]}..", 1, js(form), "H " + h.hex())
    for bad in ["", "0", "0x00", "00FFGG", "0X00FFGG",
                "BA67336EFD6A3DF3A70EEB757860763036785C182FF4CF587541A0068D09F5B0"]:
        add("rust", f"hash.rs from_str refuses {bad!r}", 1, js(bad), "E")
    for _ in range(40):
        h = bytearray(rng.randbytes(32))
        h[31] |= 1
        h = bytes(h)
        add("rule", "hex lower", 1, js(h.hex()), "H " + h.hex())
        add("rule", "hex mixed", 1, js("".join(c.upper() if rng.random() < .5 else c for c in h.hex())), "H " + h.hex())
        add("rule", "write hex", 2, h, "J " + js(h.hex()).hex())
        lit = literal("hash", h.hex().upper())
        add("rule", "literal", 3, js(lit), "H " + h.hex())
        add("rule", "write literal", 4, h, "J " + js(lit).hex())
        add("rule", "literal lower body", 3, js(literal("hash", h.hex())), "E")
        add("rule", "literal lower checksum", 3, js(lit[:-4] + lit[-4:].lower()), "E" if lit[-4:].lower() != lit[-4:] else "H " + h.hex())
        add("rule", "literal wrong checksum", 3, js(lit[:-4] + f"{(int(lit[-4:], 16) + 1) % 65536:04X}"), "E")
        add("rule", "raw hex is not the JSON form", 3, js(h.hex().upper()), "E")
        even = h[:31] + bytes([h[31] & 0xFE])
        add("rule", "even last byte (hex)", 1, js(even.hex()), "E")
        add("rule", "even last byte (literal)", 3, js(literal("hash", even.hex().upper())), "E")
        add("rule", "write literal of an unmarked hash", 4, even, "E")
        add("stricter", "literal 0X body (Rust accepts)", 3, js(literal("hash", "0X" + h.hex().upper())), "E")
    for lit in ["hash", "hash:", "hash:ABCD", "hash:ABCD#0000", "deadbeef"]:
        add("rust", f"hash.rs refuses {lit!r}", 3, js(lit), "E")
    add("rust", "iroha_config tests.rs fixture", 3, js("hash:" + "0" * 63 + "1#C50E"), "H " + "00" * 31 + "01")
    # Niue fixtures with Norito JSON hash literals (NetworkId).
    policy = niue / "niue-core/tests/fixtures/retail_fee_native_policy_v1.json"
    if policy.is_file():
        nid = json.loads(policy.read_text())["network_id"]
        add("rust", "retail_fee_native_policy_v1.json network_id", 3, js(nid),
            "H " + bytes.fromhex(nid[5:69]).hex())
    call = niue / "niue-core/tests/fixtures/native_contract_call_v1.json"
    if call.is_file():
        tx = json.loads(call.read_text()).get("transactionHashHex")
        if tx:
            add("rust", "native_contract_call_v1.json transactionHashHex", 1, js(tx), "H " + tx.lower())
    # Kagami-written genesis hashes (Rust): literal in, Display hex out.
    expected = sorted(genesis_root.glob("**/genesis.expected_hash"))
    for path in expected:
        lit = path.read_text().strip()
        h = bytes.fromhex(lit[5:69])
        add("rust", f"{path.relative_to(genesis_root)}", 3, js(lit), "H " + h.hex())
        add("rust", f"{path.relative_to(genesis_root)} (write)", 4, h, "J " + js(lit).hex())

    # MultisigProposalId / nonce (occurrence.rs tests).
    ab = bytes([0xAB] * 32)
    add("rust", "occurrence.rs nonce [0xab;32]", 5, js(ab.hex()), "P " + ab.hex())
    add("rust", "occurrence.rs write [0xab;32]", 6, ab, "J " + js(ab.hex()).hex())
    add("rust", "occurrence.rs upper case refused", 5, js(ab.hex().upper()), "E")
    for bad in ["", "0" * 64, "A" * 64, "a" * 63, "a" * 65, "0x" + "a" * 64, " " + "a" * 64]:
        add("rust", f"occurrence.rs refuses {bad[:8]!r}..({len(bad)})", 5, js(bad), "E")
    add("rust", "occurrence.rs zero not written", 6, bytes(32), "E")
    for _ in range(20):
        v = rng.randbytes(32)
        add("rule", "proposal id", 5, js(v.hex()), "P " + v.hex())
        add("rule", "proposal id write", 6, v, "J " + js(v.hex()).hex())

    # DataSpaceId / LaneId (topology/tests.rs).
    for text, v in [("0", 0), ("7", 7), ("4294967295", 4294967295), ("18446744073709551615", 18446744073709551615)]:
        add("rust", f"topology dataspace {text}", 7, text.encode(), f"D {v}")
    for text in ["-1", "1.5", "null", "[]", "\"1\"", "18446744073709551616", "-0", "1e3"]:
        add("rust", f"topology dataspace refuses {text}", 7, text.encode(), "E")
    add("rust", "topology lane u32::MAX", 8, b"4294967295", "L 4294967295")
    add("rust", "topology lane 4294967296 refused", 8, b"4294967296", "E")
    for v in [0, 7, 4294967295, 18446744073709551615, 123456789]:
        add("rule", f"dataspace write {v}", 9, v.to_bytes(8, "big"), "J " + str(v).encode().hex())

    # PublicKey (lib_tests.rs, multihash.rs, iroha_config tests).
    keys = [
        ("lib_tests.rs Ed25519", "ed01201509A611AD6D97B01D871E58ED00C8FD7C3917B6CA61A8C2833A19E000AAC2E4", 1),
        ("lib_tests.rs secp256k1", "e701210312273E8810581E58948D3FB8F9E8AD53AAA21492EBB8703915BBB565A21B7FCC", 4),
        ("node_config tests.rs bls_normal", "ea01309060D021340617E9554CCBC2CF3CC3DB922A9BA323ABDF7C271FCC6EF69BE7A8DEBCA7D9E96C0F0089ABA22CDAADE4A2", 3),
    ]
    # multihash.rs test_encode_sm2_public_key checks only the text encoding of
    # parts: its point (the GB/T 32918 example for ALICE123@YAHOO.COM) is not on
    # sm2p256v1, so PublicKey::from_str and the JSON reader refuse the text.
    add("rust", "multihash.rs SM2 encoder vector (point not on sm2p256v1)", 10,
        js("8626550012414C494345313233405941484F4F2E434F4D040AE4C7798AA0F119471BEE11825BE46202BB79E2A5844495E97C04FF4DF2548A7C0240F88F1CD4E16352A73C17B7F16F07353E53A176D684A9FE0C6BB798E857"), "E")
    for path in sorted(genesis_root.glob("**/genesis.public_key")):
        text = path.read_text().strip()
        keys.append((str(path.relative_to(genesis_root)), text, CURVES[varint(text, 0)[0]]))
    for label, text, curve in keys:
        code, at = varint(text, 0)
        size, header = varint(text, at)
        assert CURVES[code] == curve and len(text) - header == 2 * size, label
        payload = bytes.fromhex(text[header:])
        add("rust", label, 10, js(text), f"K {curve} {payload.hex()}")
        add("rust", label + " (write)", 11, bytes([curve]) + payload, "J " + js(text).hex())
    ed = keys[0][1]
    for bad, why in [(ed.lower(), "all lower case"), (ed.upper(), "all upper case"),
                     ("ED0120" + ed[6:], "upper-case header"),
                     (ed[:6] + ed[6:].lower(), "lower-case payload"),
                     ("ed8120001509A611AD6D97B01D871E58ED00C8FD7C3917B6CA61A8C2833A19E000AAC2E4", "non-minimal varint"),
                     ("0x" + ed, "0x prefix"), ("ed25519:" + ed, "algorithm prefix (JSON)"),
                     ("ed0121" + ed[6:], "length mismatch"), ("ff0120" + ed[6:], "unknown multicodec"),
                     ("", "empty"), (ed + "0", "trailing digit"), ("ed011f" + "11" * 31, "31-byte Ed25519 key")]:
        add("rust", f"multihash refuses {why}", 10, js(bad), "E")
    add("stricter", "lib_tests.rs bls_small (BLS G2 not admitted here)", 10,
        js("eb01609051D4A9C69402423413EBBA4C00BC82A0102AA2B783057BD7BCEE4DD17B37DE5D719EE84BE43783F2AE47A673A74B8315DD3E595ED1FBDFAC17DA1D7A36F642B423ED18275FAFD671B1D331439D22F12FB6EB436A47E8656F182A78DF29D310"), "E")

    # Name and DomainId (name.rs, domain.rs tests).
    for good in ["nzd", "a" * 255, "alice", "xor", "Treasury"]:
        add("rust", f"name {good[:10]}", 12, js(good), "N " + good.encode().hex())
    for bad in ["", " ", "@", "#", "$", " leading", "trailing ", "in side", "alice@banka", "a" * 256, "a\u0001b", "a\tb"]:
        add("rust", f"name refuses {bad[:12]!r}", 12, js(bad), "E")
    add("stricter", "name é (Rust accepts NFC)", 12, js("é"), "E")
    for text, canon in [("Treasury.CentralBank", "treasury.centralbank"), ("a.b", "a.b"), ("niue.universal", "niue.universal")]:
        add("rust", f"domain {text}", 13, js(text), "M " + canon.encode().hex())
    for bad in ["niue", "a.b.c", " a.b", "a.b ", ".b", "a.", "bad label.x", "a\u3002b"]:
        add("rust", f"domain refuses {bad!r}", 13, js(bad), "E")
    add("stricter", "domain 例え.テスト (Rust: xn--r8jz45g.xn--zckzah)", 13, js("例え.テスト"), "E")
    return out


def run(package, kamotsu, records, mode):
    stdin = b"".join(records)
    if mode != "interpreter":
        built = subprocess.run([kamotsu.resolve(), "--package", package, "build"], capture_output=True)
        if built.returncode == 0:
            print(f"runner: native build of {package} by {kamotsu}")
            native = subprocess.run([package / "target/debug" / NAME], input=stdin,
                                    capture_output=True, env={**os.environ, "PATH": ""}, check=True)
            return native.stdout.decode().splitlines()
        errors = [line for line in (built.stdout + built.stderr).decode().splitlines()
                  if line.startswith("error")]
        print("runner: native build refused: " + "; ".join(errors[:3]))
        if mode == "native":
            raise SystemExit("native build refused and --native given")
    print(f"runner: reference interpreter (`kamotsu run`) of {package}")
    lines = []
    chunk = 40
    for i in range(0, len(records), chunk):
        with tempfile.TemporaryFile() as feed:
            feed.write(b"".join(records[i:i + chunk]))
            feed.seek(0)
            out = subprocess.run([kamotsu.resolve(), "--package", package, "run"], stdin=feed,
                                 capture_output=True)
        if out.returncode != 0:
            errors = [line for line in (out.stdout + out.stderr).decode().splitlines() if line.startswith("error")]
            raise SystemExit("interpreter run failed: " + "; ".join(errors[:3]))
        lines.extend(out.stdout.decode().splitlines()[-len(records[i:i + chunk]):])
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    niue = LIBRARIES.parents[1] / "niue-payments"
    if not niue.is_dir():
        niue = Path.home() / "soramitsudev/niue-payments"
    parser.add_argument("--niue", type=Path, default=niue, help="niue-payments checkout (read only)")
    parser.add_argument("--genesis-root", type=Path, default=GENESIS_ROOT)
    parser.add_argument("--package", type=Path, default=HERE)
    parser.add_argument("--kamotsu", type=Path, required=True)
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--native", action="store_true")
    runner.add_argument("--interpreter", action="store_true")
    args = parser.parse_args()
    if not (args.niue / "niue-core/tests/fixtures").is_dir():
        raise SystemExit(f"no Niue fixtures under {args.niue}")
    labelled = cases(args.niue, args.genesis_root)
    mode = "native" if args.native else "interpreter" if args.interpreter else "auto"
    lines = run(args.package, args.kamotsu, [r for _, r, _ in labelled], mode)
    if len(lines) != len(labelled):
        raise ValueError(f"expected {len(labelled)} lines, got {len(lines)}")
    bad = 0
    counts = {}
    for (label, _, expect), line in zip(labelled, lines):
        kind = label.split(":", 1)[0]
        counts[kind] = counts.get(kind, 0) + 1
        if line != expect:
            bad += 1
            print(f"MISMATCH {label}: expected {expect[:90]}, got {line[:90]}")
    summary = ", ".join(f"{k} {v}" for k, v in sorted(counts.items()))
    if bad:
        raise SystemExit(f"{bad} of {len(labelled)} cases differ ({summary})")
    print(f"All {len(labelled)} cases matched ({summary}).")


if __name__ == "__main__":
    main()
