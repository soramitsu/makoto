"""Compare the host trials with integer, checksum, SM3 and credit-frame reference results."""
import argparse
import hashlib
from itertools import product
from pathlib import Path
import random
import struct

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory
from writers.compare import crc64


def compact_frame(name, payload):
    schema = hashlib.sha256(b"norito:v1:type-name\0" + name).digest()[:16]
    header = b"NRT0\0\0" + schema + struct.pack("<BQQB", 0, len(payload), crc64(payload), 2)
    return header + payload


def arithmetic():
    rng = random.Random(0xB032)
    for name, p in (("secp256k1", 2**256 - 2**32 - 977),
                    ("sm2_verify", 2**256 - 2**224 - 2**96 + 2**64 - 1)):
        inverse = pow(2**256, -1, p)
        edges = [0, 1, 2**32 - 1, 2**32, 2**128 - 1, 2**224, p - 2, p - 1]
        pairs = list(product(edges, repeat=2))
        pairs.extend((rng.randrange(p), rng.randrange(p)) for _ in range(64))
        for a, b in pairs:
            values = [a, b, (a + b) % p, (a - b) % p, a * b * inverse % p]
            yield name + " " + " ".join(f"{v:064x}" for v in values)


def checksums():
    alphabet = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    taps = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
    for variant, final in enumerate((1, 0x2bc830a3)):
        for hrp in (b"a", b"bc", b"p" * 83):
            expanded = [x >> 5 for x in hrp] + [0] + [x & 31 for x in hrp]
            maximum = (1023 - len(hrp) - 7) * 5 // 8
            for n in [*range(10), 31, 32, 33, maximum]:
                data = bytes((17 + 59 * i) % 256 for i in range(n))
                bits = int.from_bytes(data, "big") << (-8 * n % 5)
                groups = [(bits >> (5 * i)) & 31 for i in reversed(range((8 * n + 4) // 5))]
                remainder = 1
                for symbol in expanded + groups + [0] * 6:
                    high = remainder >> 25
                    remainder = ((remainder & 0x1ffffff) << 5) ^ symbol
                    for i, tap in enumerate(taps):
                        if high & (1 << i):
                            remainder ^= tap
                check = bytes(((remainder ^ final) >> (5 * i)) & 31 for i in reversed(range(6)))
                text = hrp + b"1" + bytes(alphabet[x] for x in [*groups, *check])
                yield f"bech {variant} {hrp.hex()} {data.hex() or '-'} {check.hex()} {text.hex()}"


def credit():
    def field(value):
        return bytes([len(value)]) + value

    def word(n):
        return field(struct.pack("<Q", n))

    for kind in range(5):
        cls = 5 if kind >= 3 else kind
        binding = bytes(range(32))
        seq = 2**64 - 1 - kind
        length = 1 if kind >= 3 else 2**32 + kind
        body = bytes([1, 1, 1, kind, 1, cls]) + field(binding) + word(seq) + word(length)
        schema = bytes.fromhex("63faa1b8cf1ae26a7032442a26a0942b")
        header = b"NRT0\0\0" + schema + struct.pack("<BQQB", 0, len(body), crc64(body), 2)
        yield f"record {kind} {cls} {seq} {length} {(header + body).hex()}"

    def offer(rows, valid):
        body = bytes([1, 1, 1, 2]) + field(bytes(range(6)))
        body += b"".join(field(b"".join(map(word, row))) for row in rows)
        body += field(bytes(range(32)))
        wire = compact_frame(b"iroha_p2p::peer::receive_credit::GeometryOfferV1", body)
        cells = " ".join(str(x) for row in rows for x in row)
        return f"offer {int(valid)} {cells} {wire.hex()}"

    # Recompute the checksum after every individual invalid geometry edit.
    for bound in [1, 2147483643]:
        maximum = [bound, 2, 3, 4, 5, 6]
        primary = [x + 580 for x in maximum]
        rows = [[2**61 - 1, 2, 3, 4, 5, 1], primary, [3 * primary[0], 1, 2, 3, 0, 0], maximum]
        yield offer(rows, True)
        for index in range(6):
            edits = [(0, 0), (0, 2**61), (1, primary[index] - 1), (3, 0), (3, 2147483644)]
            if index == 0 or index >= 4:
                edits.append((2, 3 * primary[0] - 1 if index == 0 else 1))
            for row, value in edits:
                bad = [r.copy() for r in rows]
                bad[row][index] = value
                if row == 3 and value > bound:
                    bad[1][index] = value + 580
                    if index == 0:
                        bad[2][0] = 3 * (value + 580)
                yield offer(bad, False)


def signatures():
    """Synthetic public test cases with both the public point and the nonce point equal to G."""
    message = b"Makoto field arithmetic"
    digest = hashlib.sha256(message).digest()
    gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    s = (int.from_bytes(digest, "big") + gx) % n
    yield f"ecdsa 02{gx:064x} {digest.hex()} {gx:064x}{min(s, n - s):064x}"

    identity = b"Makoto"
    gx = 0x32C4AE2C1F1981195F9904466A39C9948FE30BBFF2660BE1715A4589334C74C7
    gy = 0xBC3736A2F4F6779C59BDCEE36B692153D0A9877CC62A474002DF32E52139F0A0
    p = 2**256 - 2**224 - 2**96 + 2**64 - 1
    n = 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFF7203DF6B21C6052B53BBF40939D54123
    b = (gy**2 - gx**3 + 3 * gx) % p
    domain = struct.pack(">H", 8 * len(identity)) + identity
    domain += b"".join(x.to_bytes(32, "big") for x in (p - 3, b, gx, gy, gx, gy))
    z = hashlib.new("sm3", domain).digest()
    e = int.from_bytes(hashlib.new("sm3", z + message).digest(), "big")
    r = (e + gx) % n
    s = (1 - r) * pow(2, -1, n) % n
    key = struct.pack(">H", len(identity)) + identity + b"\x04" + domain[-64:]
    yield f"sm2 {key.hex()} {message.hex()} {r:064x}{s:064x} {z.hex()}"


def cases(peer):
    yield from arithmetic()
    yield from signatures()
    yield from checksums()
    for n in [0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 255]:
        data = bytes(range(n))
        yield f"sm3 {data.hex() or '-'} {hashlib.new('sm3', data).hexdigest()}"
    if peer:
        yield from credit()


def comparisons(peer):
    shared = {
        "bech32_checksum::decode": 492, "bech32_checksum::digits": 84, "bech32_checksum::encode": 174,
        "i105_account::sentinel": 13, "secp256k1::verify_prehash": 2, "sm2_verify::identity_hash": 1,
        "sm2_verify::verify": 2, "sm3::digest": 14,
    }
    for module in ("secp256k1", "sm2_verify"):
        shared[module + "::multiply_digit"] = 1
        for op in ("ge", "integer", "mul", "plus", "sub"):
            shared[module + "::" + op] = 128
    if peer:
        return shared | {
            "credit_record::decode": 40, "credit_record::encode": 5, "profile_identity::insert": 14,
            "receive_credit::decode": 82, "receive_credit::encode": 68,
        }
    return shared | {
        "http_field::name_byte": 256, "http_field::normalize_name": 256, "http_field::value": 512,
        "http_status::digits": 1001, "http_status::read": 1001, "httparse::chunk_size": 72,
        "httparse::header_end": 685, "httparse::response": 338,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with shared.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    peer = name == "iroha_p2p"
    data = "\n".join(cases(peer)) + "\n"
    run_comparisons("shared", args.driver, source / name, tree, data.encode(), comparisons(peer),
                    cases=(20, 68) if peer else (15, 48))


if __name__ == "__main__":
    main()
