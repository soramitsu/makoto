"""Compare split resource responses, canonical request bytes and range hashes on linked exports."""
import argparse
import base64
import hashlib
from pathlib import Path
import struct

if __package__:
    from .check import run_comparisons
    from .consensus import compact_frame
else:
    from check import run_comparisons
    from consensus import compact_frame
from libraries.studies.qualification import require
from report import inventory


RESOURCE = b"iroha.torii.v1.ledger.resource-names.response"
WORLD = b"iroha.sumeragi.world-state-snapshot.v1"


def field(payload):
    length = len(payload)
    header = bytearray()
    while length >= 128:
        header.append(128 | (length & 127))
        length >>= 7
    header.append(length)
    return bytes(header) + payload


def envelope(challenge, network, height, block, world, keys, *, width=None):
    empty = field(b"")
    header = field(struct.pack("<Q", height)) + empty * 11
    blob = struct.pack("<Q", len(block) if width is None else width) + block
    proof = field(header) + field(blob) + empty
    body = field(challenge) + empty + field(network) + empty * 7 + field(proof)
    signed = field(body) + empty
    return compact_frame(RESOURCE, field(signed) + field(world) + empty + field(keys) + empty)


def carriers():
    challenge = bytes(range(32))
    network = hashlib.sha256(b"network").digest()
    height = 2**64 - 1
    block = bytes(range(97, 144))
    keys = b"Contract keys"
    world = bytes(range(129))

    def case(**changes):
        values = dict(challenge=challenge, network=network, height=height,
                      block=block, world=world, keys=keys)
        return envelope(**(values | changes))

    def row(content, joins, want="-"):
        return (f"packet {content.hex()} {network.hex()} {challenge.hex()} {height} "
                f"{','.join(map(str, joins))} {want}")

    for count in (42, len(block)):
        raw = block[:count]
        packet = case(block=raw)
        spans = []
        for value in (raw, world, keys):
            start = packet.index(value)
            require(packet.count(value) == 1, "Ambiguous range marker")
            spans.extend([start, start + len(value)])
        # Include both bytes of each multi-byte length as well as the body offsets.
        joins = sorted({0, 1, 39, 40, 41, 42, 43, 44, len(packet),
                        *(p + delta for p in spans for delta in (-2, -1, 0) if p + delta >= 0)})
        yield row(packet, joins, ",".join(map(str, spans)))
    packet = case()
    for damaged in [packet[:-1], packet[:-1] + bytes([packet[-1] ^ 1]),
                    case(challenge=bytes(32)), case(network=bytes(32)), case(height=height - 1),
                    case(block=block[:41]), case(width=len(block) - 1), case(width=2**64 - 1),
                    compact_frame(RESOURCE, packet[40:] + b"\0")]:
        yield row(damaged, [0, 39, 41, len(damaged)])
    yield f"world {world.hex()} {compact_frame(WORLD, world).hex()}"


def world_windows():
    """Frame the selected bytes independently of the carrier split and output capacity."""
    def row(data, start, end, joins):
        valid = start <= end <= len(data)
        frame = compact_frame(WORLD, data[start:end]).hex() if valid else "-"
        return f"window {data.hex() or '-'} {start} {end} {','.join(map(str, joins))} {frame}"

    # Every pair of endpoints and every join, including reversed and empty spans.
    small = b"\x00\xff\xa5B"
    cuts = range(len(small) + 1)
    for start in cuts:
        for end in cuts:
            yield row(small, start, end, cuts)
    limit = 2**64 - 1
    for start, end in [(4, 5), (5, 5), (0, limit), (limit, limit), (limit, 0), (0, 2**25 - 39)]:
        yield row(small, start, end, cuts)
    yield row(b"", 0, 0, [0])
    # Independent bytes on both sides of a longer interior payload.
    yield row(hashlib.shake_256(WORLD).digest(42), 17, 33, [0, 16, 17, 18, 25, 32, 33, 34, 42])


def requests():
    network = bytes(range(32))
    challenge = bytes(reversed(network))
    signature = bytes(range(64))
    account = b"0x02000120" + network.hex().encode()
    challenge_text = challenge.hex().encode()
    digest = hashlib.sha256(b"request body").digest()
    domain = b"iroha.app.request.network.v1\0" + network
    stamps = sorted({1, 2**64 - 1, *(10**n + k for n in range(1, 20) for k in (-1, 0))})
    for i, stamp in enumerate(stamps):
        path = b"/" + b"x" * (1023 if i == len(stamps) - 1 else i)
        clock = str(stamp).encode()
        for method in [b"GET", b"POST"]:
            get = method == b"GET"
            nonce = challenge_text[:24] if get else base64.urlsafe_b64encode(challenge[:12])
            body = hashlib.sha256(b"").digest() if get else digest
            message = domain + method + b"\n" + path + b"\n\n" + body.hex().encode() + b"\n" + clock + b"\n" + nonce
            headers = (b"X-Iroha-Account: " + account + b"\r\nX-Iroha-Signature: " + base64.b64encode(signature)
                       + b"\r\nX-Iroha-Timestamp-Ms: " + clock + b"\r\nX-Iroha-Nonce: " + nonce)
            if get:
                headers += b"\r\nX-Iroha-Finality-Challenge: " + challenge_text
            headers += b"\r\n"
            values = [network, path, account, challenge, signature, digest, message, headers]
            yield f"{method.decode()} {stamp} " + " ".join(v.hex() for v in values)


def decimal_cases():
    for bits in (64, 128):
        for signed in (False, True):
            hi = 2**(bits - int(signed)) - 1
            lo = -hi - 1 if signed else 0
            # Cover every decimal width transition, including negative values.
            numbers = {lo, hi, 0, 1}
            for digits in range(1, len(str(hi))):
                for n in [10**digits - 1, 10**digits]:
                    numbers.add(n)
                    if signed:
                        numbers.add(-n)
            for n in sorted(numbers):
                kind = ("i" if signed else "u") + str(bits)
                yield f"decimal {kind} {n % 2**bits:x} {str(n).encode().hex()}"


def challenges():
    r = hashlib.sha256(b"R").digest()
    key = hashlib.sha256(b"A").digest()
    for n in [0, 1, 47, 48, 63, 64, 65, 127, 128, 129, 255, 256, 257]:
        body = hashlib.shake_128(b"message").digest(n)
        digest = hashlib.sha512(r + key + body).hexdigest()
        yield f"challenge {r.hex()} {key.hex()} {body.hex() or '-'} {digest}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with boundaries.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected the client or peer trial")
    print(f"Source tree {tree}", flush=True)
    lines = list(challenges())
    expected = {"ed25519_dalek::challenge_range": 26, "keyed_lookup::feed": 6,
                "keyed_lookup::number": 5, "keyed_schema::absorb": 6, "keyed_schema::hash_word": 3}
    if name == "iroha":
        lines.extend(decimal_cases())
        lines.extend(requests())
        lines.extend(carriers())
        lines.extend(world_windows())
        expected.update({
            "itoa::format_i64": 304, "itoa::format_u64": 164,
            "itoa::format_i128": 624, "itoa::format_u128": 316,
            "canonical_get::message": 120, "canonical_get::headers": 120,
            "canonical_get::post_message": 120, "canonical_get::post_headers": 120,
            "resource_names::open_split": 88, "resource_names::open": 11,
            "resource_names::frame_world": 67, "resource_names::frame_world_split": 349,
            "resource_names::copy_range": 64,
        })
    run_comparisons("boundaries", args.driver, source / name, tree,
                    ("\n".join(lines) + "\n").encode(), expected,
                    cases=(13, 42) if name == "iroha" else (5, 12))


if __name__ == "__main__":
    main()
